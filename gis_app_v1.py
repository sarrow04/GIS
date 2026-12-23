# GIS（地図）分析アプリ v1（Streamlit）  2026-12-23
# 変更履歴
#   v1: 新規作成。地図／メッシュ集計／近くの施設／商圏／区域ごと／密集エリア
import html
import io
import json
import os
import re
import tempfile
import zipfile

import altair as alt
import numpy as np
import pandas as pd
import pydeck as pdk
import streamlit as st
from pandas.api import types as pt

# ==================== 設定（ここだけ変える） ====================
# 【タイトル】何の設定か: 画面の一番上とブラウザのタブに出る名前
#   入れ方: 文字列  例: 'データ探偵事務所 地図捜査室'   空のとき: タイトルが空欄になる（動作には影響なし）
APP_TITLE = '地図分析アプリ'
# 【地図の背景】何の設定か: 背景に敷く地図のデザイン
#   入れ方: 'light'（明るい）/ 'dark'（暗い）/ 'road'（道路が見やすい）   空のとき: Streamlit の標準の地図
MAP_STYLE = 'road'
# 【描く点の上限】何の設定か: 地図に一度に描く数。多いとスマホで重くなる（計算には全部使う）
#   入れ方: 整数  例: 10000   空は不可（10000に戻す）
MAX_DRAW = 10000
# 【種類数の上限】何の設定か: 値の種類がこの数以下の列を「カテゴリ列」として選択肢に出す
#   入れ方: 整数  例: 50   空は不可（50に戻す）
MAX_CATS = 50
# 【乱数の種】何の設定か: 描く点を選ぶときなどに、毎回同じ結果にするための番号
#   入れ方: 整数  例: 42   空は不可（42に戻す）
SEED = 42
# ================================================================

BLUE, ORANGE = '#2F6FB5', '#D9822B'
st.set_page_config(page_title=APP_TITLE or 'app', page_icon='🗺️', layout='wide', initial_sidebar_state='collapsed')
S = st.session_state


# ---------- 共通の道具 ----------
def read_table(raw, name):
    """CSV / Excel を読む。CSVは文字コードを順に試す"""
    if name.lower().endswith(('.xlsx', '.xls')):
        return pd.read_excel(io.BytesIO(raw))
    for enc in ('utf-8-sig', 'cp932'):
        try:
            return pd.read_csv(io.BytesIO(raw), encoding=enc)
        except UnicodeDecodeError:
            continue
    raise ValueError('文字コードを判定できません。UTF-8 か Shift-JIS で保存し直してください')


def to_date(s):
    return s if pt.is_datetime64_any_dtype(s) else pd.to_datetime(s.astype('string'), errors='coerce', format='mixed')


def is_date_like(s):
    if pt.is_datetime64_any_dtype(s):
        return True
    if pt.is_numeric_dtype(s) or pt.is_bool_dtype(s):
        return False
    x = s.dropna().astype(str).head(200)
    if x.empty or not x.str.contains(r'\d{4}\s*[-/年]\s*\d{1,2}\s*[-/月]\s*\d{1,2}').mean() > .8:
        return False
    return pd.to_datetime(x, errors='coerce', format='mixed').notna().mean() > .8


def is_id_like(s):
    x = s.dropna()
    if len(x) <= 20 or pt.is_float_dtype(s) or x.nunique() / len(x) <= .95:
        return False
    # 整数の列は、金額や面積かもしれないので、列名が ID らしいときだけ ID とみなす
    return not pt.is_numeric_dtype(s) or bool(re.search(r'(^|[_\s])(id|no|code|key)$|ID$|Id$|番号|コード', str(s.name)))


def cols_of(df):
    """列を 数値・日付・カテゴリ に分ける"""
    date = [c for c in df if is_date_like(df[c])]
    num = [c for c in df if pt.is_numeric_dtype(df[c]) and not pt.is_bool_dtype(df[c]) and c not in date]
    cat = [c for c in df if c not in date and 1 <= df[c].nunique() <= MAX_CATS and (c not in num or df[c].nunique() <= 10)]
    return num, date, cat


def pick(label, options, hints=(), key=None, **kw):
    """列名の手がかりから初期値を選ぶセレクトボックス"""
    options = list(options)
    i = next((j for h in hints for j, o in enumerate(options) if h.lower() in str(o).lower()), 0)
    return st.selectbox(label, options, index=i if options else None, key=key, **kw)


def need(ok, msg):
    if not ok:
        st.info(msg)
        st.stop()


def show(df, **kw):
    st.dataframe(df, width='stretch', **kw)


def chart(c, h=320):
    st.altair_chart(c.properties(height=h).configure_axisY(labelOverlap=False).configure_legend(columns=1, labelLimit=300), width='stretch')


def download(df, name, label='CSVをダウンロード'):
    st.download_button('📥 ' + label, df.to_csv(index=False).encode('utf-8-sig'), name, 'text/csv')


def metrics(items):
    """数字を横に並べる（スマホでも縦に長くならない）"""
    with st.container(horizontal=True):
        for k, v, *delta in items:
            st.metric(k, v, *delta, width='content')


def values_of(s):
    return s.dropna().astype('string').str.strip().value_counts().index.tolist()


def esc(c):
    """列名の . [ ] : を Altair が記号と解釈しないように、描画用の安全な名前の表を作るための接頭辞"""
    return re.sub(r'([.\[\]:\\\'"])', r'\\\1', str(c))


def F(c, kind, **kw):
    return dict(field=esc(c), type=kind, title=str(c), **kw)


def set_df(new, label):
    S.history.append((label, S.df))
    S.history = S.history[-10:]
    S.df = new.reset_index(drop=True)


def load(df, name):
    df.columns = [str(c).strip() for c in df.columns]
    S.df, S.name, S.history = df, name, []


JP = (20.0, 46.5, 122.0, 154.5)   # 日本のだいたいの範囲（緯度の下・上、経度の下・上）
MESH = {'10km（2次メッシュ・6桁）': 6, '1km（3次メッシュ・8桁）': 8, '500m（9桁）': 9, '250m（10桁）': 10}
RAMP = [[222, 235, 247], [158, 202, 225], [107, 174, 214], [49, 130, 189], [8, 69, 148]]
PAL = [[47, 111, 181], [217, 130, 43], [46, 139, 87], [178, 60, 110], [120, 94, 200], [139, 90, 43], [0, 150, 160], [200, 60, 50]]
GRAY = [150, 150, 150]
R = 6371008.8   # 地球の半径（m）


# ---------- 地域メッシュ（JIS X 0410） ----------
def mesh_size(level):
    """メッシュ1つの 緯度の幅・経度の幅（度）"""
    k = {4: 1, 6: 8, 8: 80, 9: 160, 10: 320}[level]
    return 2 / 3 / k, 1 / k


def mesh_index(la, lo, level):
    """緯度経度 → メッシュの通し番号（南から何番目・西から何番目）。境界の計算誤差を避けるため、ごく小さい数を足す"""
    a, b = mesh_size(level)
    return np.floor(np.asarray(la, float) / a + 1e-7).astype(int), np.floor((np.asarray(lo, float) - 100) / b + 1e-7).astype(int)


def index_to_code(i, j, level):
    """通し番号 → メッシュコード（文字）"""
    k = {4: 1, 6: 8, 8: 80, 9: 160, 10: 320}[level]
    i, j = np.asarray(i), np.asarray(j)
    out = pd.Series(i // k).astype(str).str.zfill(2) + pd.Series(j // k).astype(str).str.zfill(2)
    i, j = i % k, j % k
    for div in {4: [], 6: [1], 8: [10, 1], 9: [20, 2, 1], 10: [40, 4, 2, 1]}[level]:
        a, b = i // div, j // div
        i, j = i % div, j % div
        # 6桁・8桁までは「縦・横」の2数字、9桁目以降は 1〜4 の1数字
        half = (level == 9 and div == 1) or (level == 10 and div in (2, 1))
        out += pd.Series(a * 2 + b + 1).astype(str) if half else pd.Series(a).astype(str) + pd.Series(b).astype(str)
    return out.to_numpy()


def clean_code(s):
    return s.astype('string').str.normalize('NFKC').str.replace(r'\.0$', '', regex=True).str.replace(r'[-\s]', '', regex=True)


def code_to_index(codes, level):
    """メッシュコード → 通し番号。読めないコードは -1"""
    I, J = np.full(len(codes), -1), np.full(len(codes), -1)
    for n, c in enumerate(codes):
        if not isinstance(c, str) or len(c) != level or not c.isdigit():
            continue
        d = [int(x) for x in c]
        i, j = d[0] * 10 + d[1], d[2] * 10 + d[3]
        if level >= 6:
            if d[4] > 7 or d[5] > 7:
                continue
            i, j = i * 8 + d[4], j * 8 + d[5]
        if level >= 8:
            i, j = i * 10 + d[6], j * 10 + d[7]
        ok = True
        for q in d[8:]:
            ok &= 1 <= q <= 4
            i, j = i * 2 + (q - 1) // 2, j * 2 + (q - 1) % 2
        if ok:
            I[n], J[n] = i, j
    return I, J


def index_center(i, j, level):
    a, b = mesh_size(level)
    return (np.asarray(i) + .5) * a, (np.asarray(j) + .5) * b + 100


def mesh_level(s):
    """列がメッシュコードなら桁数、ちがえば None"""
    if pt.is_datetime64_any_dtype(s) or pt.is_bool_dtype(s):
        return None
    x = clean_code(s.dropna().head(500))
    if x.empty:
        return None
    n = x.str.len().mode().iloc[0]
    if n not in (4, 6, 8, 9, 10):
        return None
    i, j = code_to_index(x.tolist(), int(n))
    la, lo = index_center(i, j, int(n))
    return int(n) if ((i >= 0) & (la > JP[0]) & (la < JP[1]) & (lo > JP[2]) & (lo < JP[3])).mean() > .9 else None


# ---------- 位置の読み取り ----------
def to_deg(s):
    """緯度経度の列を数値にする。「35度40分52秒」「35°40'52"」にも対応"""
    if pt.is_numeric_dtype(s):
        return s.astype(float)
    t = s.astype('string').str.normalize('NFKC').str.strip()
    v = pd.to_numeric(t, errors='coerce').astype(float)
    m = t.str.extract(r'(\d+)\s*[°度]\s*(\d+)\s*[\'′分]\s*([\d.]+)?').astype(float)
    return v.fillna(m[0] + m[1] / 60 + m[2].fillna(0) / 3600)


def guess(df, words, lo, hi):
    for c in sorted(df.columns, key=lambda c: not any(str(c).lower() == w for w in words)):
        if any(w in str(c).lower() for w in words) and to_deg(df[c].head(300)).between(lo, hi).mean() > .5:
            return c
    return None


def locate(df, key):
    """どの列を位置に使うかを選ぶ → 緯度・経度の配列"""
    lat, lon = guess(df, ['緯度', 'latitude', 'lat', 'y'], 20, 47), guess(df, ['経度', 'longitude', 'lon', 'lng', 'x'], 120, 155)
    codes = [c for c in df if mesh_level(df[c])]
    ways = ['緯度・経度の列', 'メッシュコードの列']
    way = st.radio('位置の決め方', ways, index=0 if (lat and lon) or not codes else 1, horizontal=True, key=f'{key}:way')
    cols = list(df.columns)
    if way == ways[0]:
        a, b = st.columns(2)
        with a:
            y = st.selectbox('緯度', cols, index=cols.index(lat) if lat else None, placeholder='列を選ぶ', key=f'{key}:lat')
        with b:
            x = st.selectbox('経度', cols, index=cols.index(lon) if lon else None, placeholder='列を選ぶ', key=f'{key}:lon')
        if y is None or x is None:
            return np.full(len(df), np.nan), np.full(len(df), np.nan)
        la, lo = to_deg(df[y]).to_numpy(float), to_deg(df[x]).to_numpy(float)
    else:
        if not codes:
            st.warning('メッシュコードらしい列（4・6・8・9・10桁）がありません')
            return np.full(len(df), np.nan), np.full(len(df), np.nan)
        c = st.selectbox('メッシュコード', codes, key=f'{key}:mesh')
        n = mesh_level(df[c])
        i, j = code_to_index(clean_code(df[c]).tolist(), n)
        la, lo = index_center(i, j, n)
        la, lo = np.where(i < 0, np.nan, la), np.where(i < 0, np.nan, lo)
        st.caption('メッシュの中心を、その行の位置として使います。')
    swap = (np.nan_to_num(la) > 90).mean()
    if swap > .5:
        st.warning('緯度と経度が逆のようです。選ぶ列を入れ替えてください。')
    bad = ~(np.isfinite(la) & (np.abs(la) <= 90) & np.isfinite(lo) & (np.abs(lo) <= 180))
    return np.where(bad, np.nan, la), np.where(bad, np.nan, lo)


def read_geo(raw, name):
    """GeoJSON・シェープファイル（zip）・GeoPackage を、緯度経度（WGS84）にそろえて読む"""
    import geopandas as gpd
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, 'f' + os.path.splitext(name)[1].lower())
        with open(p, 'wb') as f:
            f.write(raw)
        if p.endswith('.zip'):
            with zipfile.ZipFile(p) as z:
                inner = [n for n in z.namelist() if n.lower().endswith(('.shp', '.geojson', '.gpkg'))]
            if not inner:
                raise ValueError('zipの中に .shp か .geojson がありません')
            # 日本のデータは文字コードの指定が無いことが多いので、列名や中身が文字化けしたら Shift-JIS で読み直す
            p = f'zip://{p}!{inner[0]}'
        g = None
        for enc in (None, 'cp932'):
            try:
                g = gpd.read_file(p, **({'encoding': enc} if enc else {}))
                text = ''.join(map(str, g.columns)) + ''.join(g.drop(columns='geometry').head(50).astype(str).to_numpy().ravel())
                if not re.search('[\ufffd\x80-\x9f]', text):
                    break
            except UnicodeDecodeError:
                continue
        if g is None:
            raise ValueError('文字コードを判定できません')
    g = g[g.geometry.notna() & ~g.geometry.is_empty]
    if g.crs is None:
        x0, y0, x1, y1 = g.total_bounds
        if not (-180 <= x0 and x1 <= 180 and -90 <= y0 and y1 <= 90):
            raise ValueError('座標系の情報がなく、緯度経度にも見えません（.prj を含めたzipにしてください）')
        g = g.set_crs(4326)
    g = g.to_crs(4326)
    g['geometry'] = g.geometry.make_valid()
    return g.reset_index(drop=True)


def read_any(raw, name):
    """表の形にそろえて返す。区域のデータは中の1点を位置とし、形は S.poly に残せるように2つ目で返す"""
    if name.lower().endswith(('.csv', '.xlsx')):
        return read_table(raw, name), None
    g = read_geo(raw, name)
    p = g.geometry.representative_point()
    d = pd.DataFrame(g.drop(columns='geometry')).assign(緯度=p.y, 経度=p.x)
    return d, g if g.geom_type.str.contains('Polygon').any() else None


def second(key, label, sample):
    """2つ目のデータ（施設など）を選ぶ → 表・緯度・経度"""
    use = st.checkbox('サンプルを使う（架空）', key=f'{key}:s', value=S.name.startswith('サンプル'))
    if use:
        d = sample()
    else:
        up = st.file_uploader(label, type=TYPES, key=f'{key}:up')
        need(up, 'ファイルを選んでください')
        try:
            d = read_any(up.getvalue(), up.name)[0]
        except Exception as e:
            st.error(f'読み込めませんでした: {e}')
            st.stop()
        d.columns = [str(c).strip() for c in d.columns]
    with st.expander('2つ目のデータの位置'):
        la, lo = locate(d, key)
    ok = np.isfinite(la) & np.isfinite(lo)
    need(ok.any(), '2つ目のデータの位置が読めません。「2つ目のデータの位置」で列を選び直してください')
    st.caption(f'2つ目のデータ: {len(d):,}件' + (f'（位置が読めない {int((~ok).sum()):,}件を除く）' if not ok.all() else ''))
    return d[ok].reset_index(drop=True), la[ok], lo[ok]


# ---------- 地図 ----------
def colors_for(s):
    """列の値 → 色と凡例。数値は5段階（件数が均等）、文字は多い順に8色"""
    if s is None:
        return [PAL[0]], []
    if pt.is_numeric_dtype(s) and not pt.is_bool_dtype(s) and s.nunique() > 8:
        q = np.unique(np.nanquantile(s.astype(float), np.linspace(0, 1, 6)))
        k = np.clip(np.searchsorted(q, s.astype(float), side='right') - 1, 0, max(len(q) - 2, 0))
        ramp = [RAMP[i] for i in np.linspace(0, 4, max(len(q) - 1, 1)).round().astype(int)]
        leg = [(ramp[i], f'{q[i]:,.4g}〜{q[i + 1]:,.4g}') for i in range(len(q) - 1)]
        return [ramp[i] if ok else GRAY for i, ok in zip(k, s.notna())], leg + ([(GRAY, '欠損')] if s.isna().any() else [])
    if pt.is_numeric_dtype(s) and not pt.is_bool_dtype(s):   # 種類の少ない数値（件数など）は、小さい順に薄い色 → 濃い色
        u = sorted(s.dropna().unique())
        m = {v: [int(np.interp(p, np.linspace(0, 1, 5), [c[k] for c in RAMP])) for k in range(3)] for v, p in zip(u, np.linspace(.15, 1, len(u)))}
        return [m.get(v, GRAY) for v in s], [(m[v], f'{v:,.4g}') for v in u] + ([(GRAY, '欠損')] if s.isna().any() else [])
    t = s.astype('string').fillna('（欠損）')
    top = [v for v in t.value_counts().index if v != '（欠損）'][:8]
    m = dict(zip(top, PAL))
    return [m.get(v, GRAY) for v in t], [(m[v], v) for v in top] + ([(GRAY, 'その他・欠損')] if not t.isin(top).all() else [])


def legend(items, title=''):
    if items:
        h = ''.join(f'<span style="display:inline-block;margin:0 14px 4px 0;white-space:nowrap"><span style="display:inline-block;width:12px;height:12px;border-radius:3px;margin-right:5px;background:rgb({c[0]},{c[1]},{c[2]})"></span>{html.escape(str(t))}</span>' for c, t in items)
        st.markdown(f'<div style="font-size:14px">{html.escape(str(title))}<br>{h}</div>', unsafe_allow_html=True)


def tips(d, cols):
    """タップしたときに出す文字"""
    f = lambda v: f'{v:,.6g}' if isinstance(v, (float, np.floating)) else str(v)
    return ['\n'.join(f'{c}: {f(v)}' for c, v in zip(cols, r)) for r in d[cols].itertuples(index=False, name=None)]


def draw(layers, la, lo, height=480):
    la, lo = np.asarray(la)[np.isfinite(la)], np.asarray(lo)[np.isfinite(lo)]
    a, b, c, d = np.quantile(la, .01), np.quantile(la, .99), np.quantile(lo, .01), np.quantile(lo, .99)
    span = max((b - a) * 1.3, (d - c), .003)
    view = pdk.ViewState(latitude=float((a + b) / 2), longitude=float((c + d) / 2), zoom=float(np.clip(np.log2(230 / span), 3, 16)))
    st.pydeck_chart(pdk.Deck(layers, initial_view_state=view, map_style=MAP_STYLE or None, tooltip={'text': '{tip}'}), height=height)


def points(la, lo, color, tip, size=5, radius=None):
    d = pd.DataFrame({'la': la, 'lo': lo, 'c': [list(c) for c in (color * len(la) if len(color) == 1 else color)], 'tip': tip})
    if radius is not None:
        d['r'] = radius
    d = d[np.isfinite(d['la']) & np.isfinite(d['lo'])]
    if len(d) > MAX_DRAW:
        st.caption(f'表示を軽くするため、{len(d):,}件から {MAX_DRAW:,}件を選んで描いています（計算には全部使います）。')
        d = d.sample(MAX_DRAW, random_state=SEED)
    return pdk.Layer('ScatterplotLayer', d, get_position='[lo, la]', get_fill_color='c', get_radius='r' if radius is not None else 1, radius_units="'pixels'" if radius is None else "'meters'",
                     radius_min_pixels=size, radius_max_pixels=size if radius is None else 40, pickable=True, opacity=.75, stroked=True, get_line_color=[255, 255, 255], line_width_min_pixels=.5)


def mesh_layer(i, j, level, color, tip):
    a, b = mesh_size(level)
    y, x = np.asarray(i) * a, np.asarray(j) * b + 100
    d = pd.DataFrame({'p': [[[q, p], [q + b, p], [q + b, p + a], [q, p + a]] for p, q in zip(y, x)], 'c': [list(c) for c in (color * len(y) if len(color) == 1 else color)], 'tip': tip})
    return pdk.Layer('PolygonLayer', d.head(MAX_DRAW), get_polygon='p', get_fill_color='c', opacity=.55, stroked=True, get_line_color=[255, 255, 255], line_width_min_pixels=.5, pickable=True)


def poly_layer(g, color, tip):
    x = g[['geometry']].copy()
    # 線を少しだけ簡単にして軽くする（約10m）。計算には元の形を使う
    x['geometry'] = x.geometry.simplify(.0001)
    x['c'] = [list(c) for c in (color * len(x) if len(color) == 1 else color)]
    x['tip'] = tip
    j = json.loads(x.to_json())
    for f in j['features']:
        f['tip'] = f['properties']['tip']   # 説明の文字は一番外側に置かないと地図に出ない
    return pdk.Layer('GeoJsonLayer', j, get_fill_color='properties.c', get_line_color=[255, 255, 255], line_width_min_pixels=1, opacity=.55, pickable=True)


def tree(la, lo):
    from sklearn.neighbors import BallTree
    return BallTree(np.radians(np.c_[la, lo]), metric='haversine')


def numbers(text, lo=0):
    try:
        v = sorted({float(x) for x in re.split('[,、]', text) if x.strip()})
    except ValueError:
        v = []
    if not v or v[0] <= lo:
        st.error('0より大きい数字を、カンマ区切りで入れてください')
        st.stop()
    return v


def add_cols(df, new, label):
    """計算した列を今の表に足すボタン"""
    if st.button('今の表に列を追加する', type='primary', key=f'add:{label}'):
        set_df(df.drop(columns=[c for c in new if c in df]).join(new), label)
        S.msg = f'{len(new.columns)}列を追加しました: {"、".join(new.columns)}'
        st.rerun()


# ---------- サンプル（架空） ----------
def sample_main():
    r = np.random.default_rng(3)
    c = np.array([[35.690, 139.700], [35.658, 139.702], [35.681, 139.767], [35.728, 139.711], [35.705, 139.636]])
    k = r.choice(5, 600, p=[.28, .22, .2, .18, .12])
    p = c[k] + r.normal(0, [.012, .015], (600, 2))
    kind = r.choice(['スーパー', 'ドラッグストア', 'カフェ'], 600, p=[.3, .3, .4])
    return pd.DataFrame({'店舗ID': [f'S{i:04}' for i in range(600)], '業種': kind, '緯度': p[:, 0].round(6), '経度': p[:, 1].round(6),
                         '月間来客数': (r.gamma(4, 900, 600) * np.where(kind == 'スーパー', 1.8, 1)).round(), '面積(m2)': r.gamma(3, 90, 600).round(1)})


def sample_second():
    r = np.random.default_rng(5)
    return pd.DataFrame({'施設名': [f'駅{i + 1:02}' for i in range(25)], '緯度': r.uniform(35.64, 35.75, 25).round(6), '経度': r.uniform(139.62, 139.79, 25).round(6), '乗降客数': r.gamma(2, 40000, 25).round()})


def sample_poly():
    import geopandas as gpd
    from shapely.geometry import box
    return gpd.GeoDataFrame({'区域名': [f'区域{c}{r + 1}' for r in range(3) for c in 'ABC']},
                            geometry=[box(139.61 + .06 * c, 35.62 + .045 * r, 139.67 + .06 * c, 35.665 + .045 * r) for r in range(3) for c in range(3)], crs=4326)


# ---------- 1. 地図 ----------
def page_map(df, la, lo):
    num, date, cat = cols_of(df)
    a, b = st.columns(2)
    c = a.selectbox('色分け', ['（なし）'] + list(dict.fromkeys([x for x in num + cat if not is_id_like(df[x])])), index=0)
    s = df[c] if c in df else None
    z = b.selectbox('点の大きさ', ['（同じ）'] + [x for x in num if (df[x].dropna() >= 0).all()])
    col, leg = colors_for(s)
    tip = tips(df, list(df.columns)[:8])
    if S.get('poly') is not None and len(S.poly) == len(df):
        layer = poly_layer(S.poly, col, tip)
    else:
        rad = None
        if z in df:
            v = df[z].fillna(0).astype(float)
            rad = np.sqrt(v / (v.max() or 1)).to_numpy() * 400
        layer = points(la, lo, col, tip, 3 if rad is not None else 5, rad)
    draw([layer], la, lo)
    legend(leg, c)
    if leg and s is not None and pt.is_numeric_dtype(s) and s.nunique() > 8:
        st.caption('数値は、件数がだいたい同じになる5段階で色分けしています。')
    st.subheader('位置の確認')
    ok = np.isfinite(la) & np.isfinite(lo)
    out = ok & ~((la > JP[0]) & (la < JP[1]) & (lo > JP[2]) & (lo < JP[3]))
    same = pd.DataFrame({'a': la, 'o': lo})[ok].duplicated(keep=False).sum()
    metrics([('位置あり', f'{int(ok.sum()):,}'), ('位置なし', f'{int((~ok).sum()):,}'), ('日本の外', f'{int(out.sum()):,}'), ('同じ位置の行', f'{int(same):,}')])
    if (~ok).any() or out.any():
        st.write('**確認が必要な行**')
        show(df[~ok | out].head(200))


# ---------- 2. メッシュ集計 ----------
def page_mesh(df, la, lo):
    num = cols_of(df)[0]
    level = MESH[st.selectbox('メッシュの大きさ', list(MESH), index=2)]
    num = [c for c in num if c not in ('緯度', '経度')]
    v = st.selectbox('集計するもの', ['件数'] + [f'{c} の合計' for c in num] + [f'{c} の平均' for c in num])
    with np.errstate(invalid='ignore'):
        ok = (la > JP[0]) & (la < JP[1]) & (lo > JP[2]) & (lo < JP[3])   # 地域メッシュは日本の中だけで使える
    need(ok.any(), '日本の中にある行がないため、メッシュにできません')
    i, j = mesh_index(la[ok], lo[ok], level)
    d = df[ok].assign(_i=i, _j=j)
    g = d.groupby(['_i', '_j'])
    c = v[:-4]
    t = g.size().rename('件数').to_frame()
    if v != '件数':
        t[v] = g[c].agg('sum' if v.endswith('合計') else 'mean')
    t = t.reset_index()
    t.insert(0, 'メッシュコード', index_to_code(t['_i'].to_numpy(), t['_j'].to_numpy(), level))
    near = st.checkbox('周りの8メッシュも含めた値（周辺9メッシュ）を計算する')
    if near:
        # 9マス分をずらして足し合わせる。データの無いマスは0として扱う（平均のときは、値のあるマスの件数で重みづけ）
        w = d.groupby(['_i', '_j'])[c].agg(['sum', 'count']) if v != '件数' else t.set_index(['_i', '_j'])['件数'].to_frame('sum').assign(count=1)
        D = {k: (a, b) for k, a, b in zip(w.index, w['sum'], w['count'])}
        N = [[D.get((p + a, q + b), (0, 0)) for a in (-1, 0, 1) for b in (-1, 0, 1)] for p, q in zip(t['_i'], t['_j'])]
        S9 = np.array([[sum(x[0] for x in n), sum(x[1] for x in n)] for n in N], float)
        t[f'周辺9メッシュの{v}'] = S9[:, 0] / np.where(S9[:, 1] == 0, np.nan, S9[:, 1]) if v.endswith('平均') else S9[:, 0]
    y, x = index_center(t['_i'], t['_j'], level)
    t['中心の緯度'], t['中心の経度'] = np.round(y, 6), np.round(x, 6)
    val = st.radio('地図に出す値', [q for q in t if q.startswith(('件数', '周辺9')) or q == v], horizontal=True) if near or v != '件数' else '件数'
    col, leg = colors_for(t[val])
    out = t.drop(columns=['_i', '_j'])
    draw([mesh_layer(t['_i'], t['_j'], level, col, tips(out, [q for q in out if not q.startswith('中心')]))], y, x)
    legend(leg, val)
    st.caption(f'データのあるメッシュ: {len(t):,}個。データの無いメッシュは表に出ません。')
    show(out.sort_values(val, ascending=False).round(3), hide_index=True)
    download(out, f'mesh_{level}.csv')
    st.divider()
    st.write('**今の表の各行にも、メッシュコードと集計値を付けられます**')
    full = pd.DataFrame(index=df.index)
    m = d[['_i', '_j']].merge(t, on=['_i', '_j'], how='left').set_index(d.index)
    for q in ['メッシュコード', '件数'] + [q for q in t if q == v and v != '件数' or q.startswith('周辺9')]:
        full[q if q == 'メッシュコード' else f'メッシュ内の{q}' if not q.startswith('周辺') else q] = m[q]
    st.caption('自分の行の値も含んだ集計です。予測したい列を集計して特徴量にすると、答えが漏れるので使わないでください。')
    add_cols(df, full, 'メッシュ')


# ---------- 3. 近くの施設 ----------
def page_near(df, la, lo):
    st.caption('今の表の1行ごとに、2つ目のデータ（駅・競合店・施設など）までの距離と、近くにある数を計算します。')
    d2, a2, o2 = second('near', '施設などのデータ', sample_second)
    num = cols_of(d2)[0]
    name = pick('施設の名前の列', list(d2.columns), ['名', 'name'], key='near:n')
    rs = numbers(st.text_input('数える範囲（m、カンマ区切り）', '500, 1000'))
    v = st.selectbox('範囲内で合計する数値（任意）', ['（なし）'] + [c for c in num if c not in ('緯度', '経度')])
    pre = st.text_input('列名の頭に付ける言葉', '施設').strip()
    ok = np.isfinite(la) & np.isfinite(lo)
    q = np.radians(np.c_[la[ok], lo[ok]])
    T = tree(a2, o2)
    dist, idx = T.query(q, k=1)
    new = pd.DataFrame(index=df.index)
    new.loc[ok, f'{pre}_最寄りまでの距離(m)'] = (dist[:, 0] * R).round(1)
    new[f'{pre}_最寄りの名前'] = None
    new.loc[ok, f'{pre}_最寄りの名前'] = d2[name].astype(str).to_numpy()[idx[:, 0]]
    for r in rs:
        hits = T.query_radius(q, r / R)
        new.loc[ok, f'{pre}_{r:g}m以内の数'] = [len(h) for h in hits]
        if v in num:
            w = d2[v].fillna(0).to_numpy(float)
            new.loc[ok, f'{pre}_{r:g}m以内の{v}'] = [w[h].sum() for h in hits]
    d0 = new.iloc[:, 0]
    metrics([('最寄りまでの距離（中央値）', f'{d0.median():,.0f}m'), (f'{rs[0]:g}m以内に施設がある行', f'{(d0 <= rs[0]).sum() / ok.sum():.1%}')])
    col, leg = colors_for(d0)
    draw([points(la, lo, col, tips(new.fillna('-'), list(new.columns))), points(a2, o2, [[200, 60, 50]], [f'{name}: {x}' for x in d2[name]], 8)], la, lo)
    legend(leg + [([200, 60, 50], '施設')], '最寄りまでの距離（m）')
    st.caption('距離は直線距離です。道のりは、これより長くなります。同じデータどうしを比べると、自分自身が最寄り（0m）になります。')
    show(df.iloc[:, :3].join(new).head(200))
    add_cols(df, new, '近くの施設')


# ---------- 4. 商圏 ----------
def page_area(df, la, lo):
    num, date, cat = cols_of(df)
    way = st.radio('中心の決め方', ['今の表から選ぶ', '緯度・経度を入れる'], horizontal=True)
    ok = np.isfinite(la) & np.isfinite(lo)
    if way.startswith('今'):
        c = pick('名前の列', list(df.columns), ['名', 'name', 'id'], key='area:n')
        opts = np.flatnonzero(ok)
        k = st.selectbox('中心', opts, format_func=lambda i: str(df[c].iloc[i]))
        y, x = float(la[k]), float(lo[k])
    else:
        a, b = st.columns(2)
        y = a.number_input('緯度', -90., 90., float(np.nanmedian(la)), format='%.6f')
        x = b.number_input('経度', -180., 180., float(np.nanmedian(lo)), format='%.6f')
        k = None
    rs = numbers(st.text_input('半径（m、カンマ区切り）', '500, 1000, 2000'))
    v = st.selectbox('合計する数値', ['（件数だけ）'] + [q for q in num if q not in ('緯度', '経度')])
    p, q = np.radians(la), np.radians(lo)
    h = np.sin((p - np.radians(y)) / 2) ** 2 + np.cos(p) * np.cos(np.radians(y)) * np.sin((q - np.radians(x)) / 2) ** 2
    m = 2 * R * np.arcsin(np.sqrt(np.clip(h, 0, 1)))
    if k is not None:
        m[k] = np.nan   # 中心の店そのものは数えない
    rows = []
    for a, b in zip([0] + rs, rs):
        z = (m > a) & (m <= b) if a else m <= b
        r = {'範囲': f'{a:g}〜{b:g}m', '件数': int(z.sum()), '累計': int((m <= b).sum()), '1km²あたり': round(z.sum() / (np.pi * (b ** 2 - a ** 2) / 1e6), 2)}
        if v in num:
            r[f'{v} の合計'] = df[v][z].sum()
        rows.append(r)
    t = pd.DataFrame(rows)
    inside = m <= rs[-1]
    band = pd.Series(np.select([m <= b for b in rs], [r['範囲'] for r in rows], ''), index=df.index)
    cm = {r['範囲']: PAL[i % 8] for i, r in enumerate(rows)}
    circ = pdk.Layer('ScatterplotLayer', pd.DataFrame({'la': y, 'lo': x, 'r': rs[::-1], 'tip': [f'半径 {r:g}m' for r in rs[::-1]]}), get_position='[lo, la]', get_radius='r', filled=False, stroked=True, get_line_color=[60, 60, 60], line_width_min_pixels=1.5)
    L = [circ]
    if inside.any():
        d = df[inside]
        L.append(points(la[inside], lo[inside], [cm[b] for b in band[inside]], [a + f'\n距離: {b:,.0f}m' for a, b in zip(tips(d, list(d.columns)[:6]), m[inside])]))
    L.append(points(np.array([y]), np.array([x]), [[200, 60, 50]], ['中心'], 9))
    e = rs[-1] / 111000
    draw(L, np.array([y - e, y + e]), np.array([x - e * 1.2, x + e * 1.2]))
    legend([([200, 60, 50], '中心')] + [(c, b) for b, c in cm.items()])
    show(t, hide_index=True)
    cc = [c for c in cat if c not in num]
    if cc and inside.any():
        g = st.selectbox('内訳を見る列', cc)
        w = pd.crosstab(df[g][inside].astype('string').fillna('（欠損）'), band[inside]).reindex(columns=[r['範囲'] for r in rows], fill_value=0)
        w['合計'] = w.sum(axis=1)
        show(w.sort_values('合計', ascending=False).reset_index(), hide_index=True)
    o = df[inside].assign(**{'中心からの距離(m)': np.round(m[inside], 1), '範囲': band[inside]}).sort_values('中心からの距離(m)')
    show(o.head(200), hide_index=True)
    download(o, 'area.csv', '範囲内の一覧をCSVで保存')
    st.caption('円は直線距離です。川・線路・坂があると、実際の商圏は円より狭くなります。')


# ---------- 5. 区域ごとの集計 ----------
def page_poly(df, la, lo):
    import geopandas as gpd
    st.caption('市区町村や学区などの区域データを重ねて、それぞれの点がどの区域に入るかを調べます。')
    if st.checkbox('サンプルを使う（架空）', value=S.name.startswith('サンプル'), key='poly:s'):
        g = sample_poly()
    else:
        up = st.file_uploader('区域のデータ（GeoJSON・シェープファイルのzip）', type=['geojson', 'json', 'zip', 'gpkg'], key='poly:up')
        need(up, '区域のデータを選んでください。国土数値情報の「行政区域」などが使えます')
        try:
            g = read_geo(up.getvalue(), up.name)
        except Exception as e:
            st.error(f'読み込めませんでした: {e}')
            return
        g = g[g.geom_type.str.contains('Polygon')].reset_index(drop=True)
        need(len(g), '区域（面）のデータがありません。点や線のデータのようです')
    at = [c for c in g if c != 'geometry']
    if not at:
        g['区域番号'] = [str(i + 1) for i in range(len(g))]
        at = ['区域番号']
    keys = st.multiselect('区域の名前の列（複数選ぶとつなげます）', at, default=[next((c for h in ['区域名', '市区町村', 'N03_004', '名', 'name'] for c in at if h.lower() in c.lower()), at[0])])
    need(keys, '名前の列を選んでください')
    g['_n'] = g[keys].astype('string').fillna('').agg(' '.join, axis=1).str.strip()
    g['geometry'] = g.geometry.make_valid()
    u = g[['_n', 'geometry']].dissolve('_n', as_index=False)   # 島などで分かれた同じ名前の区域を1つにまとめる
    ok = np.isfinite(la) & np.isfinite(lo)
    P = gpd.GeoDataFrame({'k': np.flatnonzero(ok)}, geometry=gpd.points_from_xy(lo[ok], la[ok]), crs=4326)
    J = gpd.sjoin(P, u, predicate='intersects').drop_duplicates('k')
    area = pd.Series(None, index=df.index, dtype=object)
    area.iloc[J['k'].to_numpy()] = J['_n'].to_numpy()
    num = [c for c in cols_of(df)[0] if c not in ('緯度', '経度')]
    v = st.selectbox('集計するもの', ['件数', '1km²あたりの件数'] + [f'{c} の合計' for c in num] + [f'{c} の平均' for c in num], key='poly:v')
    t = u[['_n']].rename(columns={'_n': '区域'})
    lat0 = float(np.clip(u.geometry.union_all().centroid.y, -80, 80))
    t['面積(km²)'] = (u.to_crs(f'+proj=laea +lat_0={lat0} +lon_0={u.total_bounds[[0, 2]].mean()} +datum=WGS84 +units=m').area / 1e6).round(3)
    t['件数'] = t['区域'].map(area.value_counts()).fillna(0).astype(int)
    if v.startswith('1km²'):
        t[v] = (t['件数'] / t['面積(km²)'].replace(0, np.nan)).round(3)
    elif v != '件数':
        t[v] = t['区域'].map(df.groupby(area)[v[:-4]].agg('sum' if v.endswith('合計') else 'mean')).round(3)
    miss = int(ok.sum() - len(J))
    metrics([('区域の数', f'{len(t):,}'), ('区域に入った行', f'{len(J):,}'), ('どこにも入らない行', f'{miss:,}')])
    if len(u) <= 3000:
        col, leg = colors_for(t[v])
        L = [poly_layer(u, col, tips(t, list(t.columns)))]
        if st.checkbox('点も重ねる', value=False):
            L.append(points(la, lo, [[60, 60, 60]], tips(df, list(df.columns)[:5]), 3))
        b = u.total_bounds
        draw(L, np.r_[b[[1, 3]], la[ok]], np.r_[b[[0, 2]], lo[ok]])
        legend(leg, v)
    else:
        st.caption('区域が3,000を超えるため、地図は省略しています。')
    show(t.sort_values(v, ascending=False), hide_index=True)
    download(t, 'area_summary.csv')
    add_cols(df, pd.DataFrame({'区域': area}), '区域')


# ---------- 6. 密集エリア ----------
def page_dense(df, la, lo):
    from sklearn.cluster import DBSCAN
    st.caption('近くに固まっている点を見つけて、かたまりごとに番号を付けます（DBSCAN）。')
    a, b = st.columns(2)
    r = a.number_input('となりとみなす距離（m）', 10, 50000, 300, 50)
    n = b.number_input('かたまりとみなす最少の数', 2, 1000, 10)
    ok = np.flatnonzero(np.isfinite(la) & np.isfinite(lo))
    need(len(ok) <= 50000, 'この処理は5万件までです。前もって件数をしぼってください')
    lab = DBSCAN(eps=r / R, min_samples=int(n), metric='haversine', algorithm='ball_tree').fit_predict(np.radians(np.c_[la[ok], lo[ok]]))
    big = pd.Series(lab[lab >= 0]).value_counts().index
    m = {c: i + 1 for i, c in enumerate(big)}   # 大きい順に 1, 2, 3 …
    g = pd.Series(pd.NA, index=df.index, dtype='Int64')
    g.iloc[ok] = [m.get(c, 0) for c in lab]
    metrics([('かたまりの数', len(m)), ('かたまりに入った行', f'{int((g > 0).sum()):,}'), ('ばらばらの行', f'{int((g == 0).sum()):,}')])
    if not m:
        st.warning('かたまりが見つかりません。距離を大きくするか、最少の数を小さくしてください。')
    col = [PAL[(int(x) - 1) % 8] if pd.notna(x) and x > 0 else [190, 190, 190] for x in g]
    draw([points(la, lo, col, [f'かたまり: {x}' if pd.notna(x) and x else 'ばらばら' for x in g])], la, lo)
    if m:
        d = df.assign(かたまり=g, _a=la, _o=lo)[(g > 0).fillna(False)]
        k = d.groupby('かたまり')
        t = pd.DataFrame({'件数': k.size(), '中心の緯度': k['_a'].mean().round(6), '中心の経度': k['_o'].mean().round(6)})
        for c in [c for c in cols_of(df)[0] if c not in ('緯度', '経度')][:4]:
            t[f'{c}（平均）'] = k[c].mean().round(2)
        show(t.reset_index(), hide_index=True)
        st.caption('かたまりが1つにつながりすぎるときは、距離を小さくしてください。色は8色をくり返しています。')
    add_cols(df, pd.DataFrame({'かたまり番号': g}), '密集エリア')


# ---------- 画面 ----------
TYPES = ['csv', 'xlsx', 'geojson', 'json', 'zip', 'gpkg']
PAGES = {'🗺️ 地図': page_map, '🔲 メッシュ集計': page_mesh, '📍 近くの施設': page_near, '⭕ 商圏': page_area, '🏙️ 区域ごと': page_poly, '🔥 密集エリア': page_dense}
st.subheader(APP_TITLE or ' ')
with st.expander('データを選ぶ', expanded='df' not in S):
    f = st.file_uploader('CSV・Excel・GeoJSON・シェープファイル（zip）', type=TYPES, key='main_up')
    if f and S.get('file_id') != f.file_id:
        try:
            t, g = read_any(f.getvalue(), f.name)
            if t.empty:
                raise ValueError('データの行がありません')
            load(t, f.name)
            S.poly, S.file_id = g, f.file_id
            st.rerun()
        except Exception as e:
            st.error(f'読み込めませんでした: {e}')
    if st.button('サンプルデータで試す'):
        load(sample_main(), 'サンプル（架空の店舗データ）')
        S.poly = None
        st.rerun()
if 'df' not in S:
    st.info('緯度・経度かメッシュコードの列があるデータを選ぶか、サンプルデータで試してください。')
    st.stop()
st.caption(f'{S.name}　{len(S.df):,}行 × {S.df.shape[1]}列')
with st.expander('位置に使う列'):
    LA, LO = locate(S.df, 'main')
if S.get('msg'):
    st.success(S.pop('msg'))
if S.history and st.button(f'↩️ 1つ前に戻す（{S.history[-1][0]}）'):
    S.df = S.history.pop()[1]
    st.rerun()
page = st.pills('処理', list(PAGES), default=list(PAGES)[0], key='page') or S.get('last_page', list(PAGES)[0])   # もう一度押して選択が外れても同じ画面のまま
S.last_page = page
st.divider()
need((np.isfinite(LA) & np.isfinite(LO)).any(), '位置が読める行がありません。「位置に使う列」を選び直してください。住所だけのデータは、先に緯度・経度を付ける必要があります。')
PAGES[page](S.df, LA, LO)
st.divider()
download(S.df, 'gis_data.csv', '今の表をCSVで保存')
