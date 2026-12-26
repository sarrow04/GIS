# GIS（地図）分析アプリ v14（Streamlit）　※ファイル名は gis_app_v11.py のまま変えない  2026-12-24
# 変更履歴
#   v14: 「人の流れ」「商店街・歩行者道路」を追加。「人口と店」に、種類ごとの率（1万人あたりのコンビニ数など）を追加。
#        人口・駅の乗降客数・バス停を、ボタンで読み込めるように（data フォルダに置いたファイルも使う）
#   v13: 「最短ルート」で、「駅1・神社2・ラーメン1」のように種類ごとの数を決められるように
#   v12: 「最短ルート」で、滞在時間を種類・場所ごとに変えられるように。希望の順番のルートと、最短ルートを比べられるように
#   v11: 「最短ルート」で、合計の道のりが一番短くなる場所の組み合わせを自動で選べるように。自分で選ぶ一覧は、出発地から近い順に
#   v10: データを複数まとめて選べるように（1つの表にまとめる）。「近くの施設」で、今の表の中の種類（駅など）を相手に選べるように
#   v9: OpenStreetMap の種類を追加（ラーメン・寿司・ファミレス・神社・寺・駅・公園など）。「最短ルート」を追加（回る場所を選ぶと、短い順番と道を出す）
#   v8: OpenStreetMap の店を日本語の列にして読む（ダウンロード用の検索文も作れる）。「人口と店」を追加（e-Stat のメッシュ統計と店を重ねる）
#   v7: 「住所から位置」で、前もってダウンロードした住所データ（国土交通省の位置参照情報）を使えるように。住所を検索サービスに送らない
#   v6: 「住所から位置」を追加（住所の列から緯度・経度を付ける。東京大学CSISの無料サービスを利用、登録不要）
#   v5: ヒストグラムの棒が細い線になる表示の崩れなど、グラフの見た目を修正
#   v4: 「❓ 使い方」を追加（押したときだけ出る）
#   v3: 「データの中身」を追加（列の一覧・値の内訳・検索としぼり込み）。施設や区域など、2つ目のデータの中身も見られるように
#   v2: 背景を日本語の地図（国土地理院）に変更し、画面で切り替え可能に。e-Stat のメッシュ統計（txt・zip）、国土数値情報の行政区域と駅別乗降客数を、そのまま読めるように。データを替えると位置の列が前のままになる不具合を修正
#   v1: 新規作成。地図／メッシュ集計／近くの施設／商圏／区域ごと／密集エリア
import html
import io
import json
import os
import re
import tempfile
import time
import unicodedata
import urllib.request
import xml.etree.ElementTree as ET
import zipfile
from urllib.parse import quote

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
# 【地図の背景】何の設定か: 最初に出る背景の地図（画面の「地図の背景」でも変えられる）
#   入れ方: '日本語（淡い色）' / '日本語（標準）' / '航空写真' / '英語まじり' / 'なし'   空のとき: '日本語（淡い色）'
MAP_STYLE = '日本語（淡い色）'
# 【描く点の上限】何の設定か: 地図に一度に描く数。多いとスマホで重くなる（計算には全部使う）
#   入れ方: 整数  例: 10000   空は不可（10000に戻す）
MAX_DRAW = 10000
# 【種類数の上限】何の設定か: 値の種類がこの数以下の列を「カテゴリ列」として選択肢に出す
#   入れ方: 整数  例: 50   空は不可（50に戻す）
MAX_CATS = 50
# 【乱数の種】何の設定か: 描く点を選ぶときなどに、毎回同じ結果にするための番号
#   入れ方: 整数  例: 42   空は不可（42に戻す）
SEED = 42
# 【住所検索の上限】何の設定か: 「住所から位置」で、1回押したときに調べる住所の数。残りは、もう一度押すと続きから調べる
#   入れ方: 整数  例: 500   空は不可（500に戻す）。相手は大学の無料サービスなので、大きくしすぎない
GEO_MAX = 500
# 【住所検索の間隔】何の設定か: 住所を1件調べるごとに待つ秒数。相手のサーバーに負担をかけないため
#   入れ方: 数字  例: 0.5   空は不可（0.5に戻す）。0.5より短くしない
GEO_WAIT = 0.5
# 【道のりの倍率】何の設定か: 「最短ルート」で道路データを使わないとき、直線の長さを何倍して道のりとみなすか
#   入れ方: 1以上の数字  例: 1.3   空は不可（1.3に戻す）。川や線路が多い地域は 1.5 くらいにする
ROAD_FACTOR = 1.3
# 【データを置くフォルダ】何の設定か: 自動で読み込むデータ（人口・駅・バス停）を、先に探すフォルダ。このファイルと同じ場所に作る
#   入れ方: フォルダの名前  例: 'data'   空のとき: フォルダは見ないで、毎回インターネットから取る
#   置くファイル: ダウンロードしたzipを、名前を変えずにそのまま（人口 tblT001141….zip、駅 S12-….zip、バス停 P11-….zip）
DATA_DIR = 'data'
# 【自動で読み込むデータの場所】何の設定か: ボタンを押したときに取りに行く先。新しい年のデータが出たら、番号を書きかえる
#   入れ方: URL。{code} は1次メッシュの番号、{pref} は都道府県の番号に、自動で置きかわる   空のとき: そのデータはボタンで読み込めない（ファイルは選べる）
URL_POP = 'https://www.e-stat.go.jp/gis/statmap-search/data?statsId=T001141&code={code}&downloadType=2'   # 国勢調査 2020年 500mメッシュ 人口と世帯
URL_STATION = 'https://nlftp.mlit.go.jp/ksj/gml/data/S12/S12-25/S12-25_GML.zip'   # 国土数値情報 駅別乗降客数（2024年度まで）
URL_BUS = 'https://nlftp.mlit.go.jp/ksj/gml/data/P11/P11-22/P11-22_{pref}_GML.zip'   # 国土数値情報 バス停留所（2022年）
# ================================================================

BLUE, ORANGE = '#2F6FB5', '#D9822B'
st.set_page_config(page_title=APP_TITLE or 'app', page_icon='🗺️', layout='wide', initial_sidebar_state='collapsed')
S = st.session_state


# ---------- 背景の地図 ----------
GSI = {'日本語（淡い色）': 'pale/{z}/{x}/{y}.png', '日本語（標準）': 'std/{z}/{x}/{y}.png', '航空写真': 'seamlessphoto/{z}/{x}/{y}.jpg'}
MAPS = list(GSI) + ['英語まじり', 'なし']


def map_style(name):
    """背景の設定を、地図の部品が読める形（住所のような1行の文字）にする。ダウンロードは不要で、表示のたびにブラウザが読みに行く"""
    if name == '英語まじり':
        return 'road'
    st_ = {'version': 8, 'sources': {}, 'layers': [{'id': 'bg', 'type': 'background', 'paint': {'background-color': '#ffffff'}}]}
    if name in GSI:
        st_['sources']['gsi'] = {'type': 'raster', 'tiles': ['https://cyberjapandata.gsi.go.jp/xyz/' + GSI[name]], 'tileSize': 256, 'minzoom': 2, 'maxzoom': 18, 'attribution': '国土地理院'}
        st_['layers'].append({'id': 'gsi', 'type': 'raster', 'source': 'gsi'})
    return 'data:application/json;charset=utf-8,' + quote(json.dumps(st_, ensure_ascii=False))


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
    st.altair_chart(c.properties(height=h).configure_axisY(labelOverlap=False).configure_legend(columns=2, labelLimit=300), width='stretch')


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
    S.load_no, S.pos, S.geo_fix, S.geo_ask = S.get('load_no', 0) + 1, None, {}, []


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
    if key.startswith('main') and S.get('pos') and all(c in df for c in S.pos):
        lat, lon = S.pos   # 「住所から位置」で付けた列を使う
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
                inner = sorted((n for n in z.namelist() if n.lower().endswith(('.shp', '.geojson', '.gpkg')) and not n.startswith('__MACOSX')), key=lambda n: not n.lower().endswith('.geojson'))   # 両方あれば文字化けしにくい GeoJSON
            if not inner:
                raise ValueError('zipの中に .shp か .geojson がありません')
            # 日本のデータは文字コードの指定が無いことが多いので、列名や中身が文字化けしたら Shift-JIS で読み直す
            p = f'zip://{p}!{inner[0]}'
        g = None
        for enc in (None, 'cp932'):
            try:
                g = gpd.read_file(p, **({'encoding': enc} if enc else {}))
                text = ''.join(map(str, g.columns)) + ''.join(map(str, g.drop(columns='geometry').head(50).to_numpy().ravel()))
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
    for c in g.columns.drop('geometry'):   # 1マスの中に一覧が入っている列（GeoJSON にある）は、集計できるように文字にする
        if g[c].map(lambda v: isinstance(v, (list, dict, tuple, set, np.ndarray))).any():
            g[c] = g[c].map(lambda v: str(list(v)) if isinstance(v, np.ndarray) else str(v) if isinstance(v, (list, dict, tuple, set)) else v)
    return g.reset_index(drop=True)


# ---------- OpenStreetMap ----------
# 店の種類: 日本語の名前 → (分類, タグの名前, タグの値)
OSM = {'スーパー': ('買い物', 'shop', 'supermarket'), 'コンビニ': ('買い物', 'shop', 'convenience'), 'ドラッグストア': ('買い物', 'shop', 'chemist'), '薬局': ('医療', 'amenity', 'pharmacy'),
       'デパート': ('買い物', 'shop', 'department_store'), 'ショッピングモール': ('買い物', 'shop', 'mall'), 'パン屋': ('買い物', 'shop', 'bakery'), '服': ('買い物', 'shop', 'clothes'), '本屋': ('買い物', 'shop', 'books'),
       '家電': ('買い物', 'shop', 'electronics'), 'ホームセンター': ('買い物', 'shop', 'doityourself'), '100円ショップなど': ('買い物', 'shop', 'variety_store'), '花屋': ('買い物', 'shop', 'florist'), '酒屋': ('買い物', 'shop', 'alcohol'), 'お菓子': ('買い物', 'shop', 'confectionery'), '自転車': ('買い物', 'shop', 'bicycle'),
       '美容院・理容店': ('サービス', 'shop', 'hairdresser'), 'エステ・ネイル': ('サービス', 'shop', 'beauty'), 'クリーニング': ('サービス', 'shop', 'dry_cleaning'), 'コインランドリー': ('サービス', 'shop', 'laundry'),
       'レストラン': ('飲食', 'amenity', 'restaurant'), 'カフェ': ('飲食', 'amenity', 'cafe'), 'ファストフード': ('飲食', 'amenity', 'fast_food'), '居酒屋': ('飲食', 'amenity', 'pub'), 'バー': ('飲食', 'amenity', 'bar'),
       '銀行': ('サービス', 'amenity', 'bank'), '郵便局': ('サービス', 'amenity', 'post_office'), 'ガソリンスタンド': ('サービス', 'amenity', 'fuel'),
       '診療所': ('医療', 'amenity', 'clinic'), '医院': ('医療', 'amenity', 'doctors'), '歯科': ('医療', 'amenity', 'dentist'), '病院': ('医療', 'amenity', 'hospital'),
       '幼稚園': ('教育', 'amenity', 'kindergarten'), '保育園': ('教育', 'amenity', 'childcare'), '学校': ('教育', 'amenity', 'school'),
       '駅': ('交通', 'railway', 'station'), '駐車場': ('交通', 'amenity', 'parking'), '図書館': ('公共', 'amenity', 'library'), '役所': ('公共', 'amenity', 'townhall'), '交番・警察署': ('公共', 'amenity', 'police'), 'トイレ': ('公共', 'amenity', 'toilets'),
       '公園': ('遊び・観光', 'leisure', 'park'), '観光名所': ('遊び・観光', 'tourism', 'attraction'), '美術館・博物館': ('遊び・観光', 'tourism', 'museum'), 'ホテル': ('遊び・観光', 'tourism', 'hotel'), '銭湯・温泉': ('遊び・観光', 'amenity', 'public_bath'),
       '映画館': ('遊び・観光', 'amenity', 'cinema'), 'カラオケ': ('遊び・観光', 'amenity', 'karaoke_box'), 'ジム': ('遊び・観光', 'leisure', 'fitness_centre'), 'ゲームセンター': ('遊び・観光', 'leisure', 'amusement_arcade')}
OSM_JA = {(k, v): (g, n) for n, (g, k, v) in OSM.items()}
# 飲食店のくわしい種類: 名前 → (料理のタグの値, 店名に入っている言葉)。料理のタグが無い店は、店名で見分ける
FOOD = {'ラーメン': ('ramen', 'ラーメン|らーめん|らあめん|らぁ麺|らぁめん|拉麺|中華そば|つけ麺|つけめん'), '寿司': ('sushi', '寿司|鮨|すし|スシロー'), 'うどん・そば': ('udon|soba', 'うどん|そば|蕎麦'), '焼肉': ('yakiniku|korean_barbecue', '焼肉|焼き肉|牛角'),
        '焼き鳥': ('yakitori', '焼き鳥|焼鳥|やきとり|鳥貴族'), '牛丼': ('gyudon|beef_bowl', '吉野家|すき家|松屋|なか卯'), 'カレー': ('curry|japanese_curry|indian', 'カレー|CoCo壱番屋'), '中華': ('chinese', '中華|中国料理|餃子'), 'イタリアン': ('italian|pizza|pasta', 'イタリア|ピザ|ピッツァ|パスタ'),
        'ハンバーガー': ('burger', 'マクドナルド|モスバーガー|バーガー'), 'とんかつ': ('tonkatsu', 'とんかつ|かつや'), 'お好み焼き': ('okonomiyaki', 'お好み焼|もんじゃ')}
# ファミレスは専用のタグが無いので、チェーン名で見分ける。足したい店は「|」で区切って書き足す
FAMILY = 'ガスト|サイゼリヤ|サイゼリア|デニーズ|ジョナサン|ココス|ロイヤルホスト|バーミヤン|ジョイフル|ビッグボーイ|びっくりドンキー|夢庵|華屋与兵衛|和食さと|とんでん|藍屋|フォルクス|カウボーイ家族'
PRAY = {'神社': ('shinto', '神社|神宮|八幡宮|天満宮|稲荷|大社|権現'), '寺': ('buddhist', '寺$|院$|不動|観音|地蔵'), '教会': ('christian', '教会|チャーチ')}
KINDS = ['ファミレス'] + list(FOOD) + list(PRAY) + list(OSM)


def fine_kind(amenity, cuisine, religion, name):
    """タグだけでは大まかすぎる 飲食店・寺社 を、くわしい種類に分ける → (分類, 種類)。分けられないときは None"""
    name = unicodedata.normalize('NFKC', str(name or ''))
    if amenity == 'place_of_worship':
        for n, (v, w) in PRAY.items():
            if religion == v or (not religion and re.search(w, name)):
                return '神社・寺など', n
        return '神社・寺など', 'その他の宗教施設'
    if amenity not in ('restaurant', 'fast_food'):
        return None
    if re.search(FAMILY.replace('ガスト', 'ガスト(?!ロ)'), name):
        return '飲食', 'ファミレス'
    for t in re.split(r'\s*;\s*', str(cuisine or '').lower()):
        for n, (v, _) in FOOD.items():
            if t in v.split('|'):
                return '飲食', n
    for n, (_, w) in FOOD.items():
        if re.search(w, name) and not (n == 'うどん・そば' and re.search('焼き?そば|まぜそば', name)):
            return '飲食', n
    return None


def is_osm(cols):
    return bool({'@id', 'osm_id'} & set(cols)) or {'name', 'shop'} <= set(cols) or {'name', 'amenity'} <= set(cols)


def osm_table(d, la, lo, ids):
    """OpenStreetMap のタグの表 → 店名・種類・分類… の表。点と建物で二重に登録された店は1つにする"""
    d = d.reset_index(drop=True)
    e = pd.Series([None] * len(d), dtype=object)
    raw = lambda c: d[c].astype(object).where(d[c].notna(), None) if c in d else e
    first = lambda *c: pd.concat([raw(x) for x in c], axis=1).bfill(axis=1).iloc[:, 0]
    key, val = e.copy(), e.copy()
    if 'fclass' in d:   # Geofabrik の配布ファイル（shp）は、種類が fclass の1列にまとまっている
        val = raw('fclass')
        key = val.map(lambda v: next((k for k, x in OSM_JA if x == v), 'fclass'))
    for k in ('shop', 'amenity', 'tourism', 'leisure', 'healthcare', 'office', 'craft', 'railway', 'public_transport'):
        hit = val.isna() & raw(k).notna()
        key, val = key.mask(hit, k), val.mask(hit, raw(k))
    shop_name = first('name:ja', 'name', 'brand:ja', 'brand', 'operator')
    pair = [(fine_kind(v, c, g, f'{n or ""} {b or ""}'.strip()) if v in ('restaurant', 'fast_food', 'place_of_worship') else None) or OSM_JA.get((k, v)) for k, v, c, g, n, b in zip(key, val, raw('cuisine'), raw('religion'), shop_name, first('brand:ja', 'brand'))]
    # 駅名には「駅」が付いていないので足す
    shop_name = pd.Series([f'{n}駅' if n and p and p[1] == '駅' and not str(n).endswith('駅') else n for n, p in zip(shop_name, pair)], dtype=object)
    big = {'shop': '買い物', 'amenity': '施設', 'tourism': '観光', 'leisure': '遊び・運動', 'healthcare': '医療', 'office': '会社・事務所', 'craft': '職人', 'railway': '鉄道', 'public_transport': '交通'}
    addr = pd.concat([raw(c) for c in ('addr:province', 'addr:city', 'addr:suburb', 'addr:quarter', 'addr:neighbourhood', 'addr:block_number', 'addr:housenumber')], axis=1).fillna('')
    num = addr.iloc[:, 5].astype(str) + np.where((addr.iloc[:, 5] != '') & (addr.iloc[:, 6] != ''), '-', '') + addr.iloc[:, 6].astype(str)
    full = raw('addr:full').where(raw('addr:full').notna(), addr.iloc[:, :5].astype(str).agg(''.join, axis=1) + num)
    out = pd.DataFrame({'店名': shop_name, '支店名': first('branch:ja', 'branch'), '種類': [p[1] if p else v for p, v in zip(pair, val)], '分類': [p[0] if p else big.get(k) for p, k in zip(pair, key)],
                        'チェーン名': first('brand:ja', 'brand'), '料理': raw('cuisine'), '住所': full.replace('', None), '営業時間': raw('opening_hours'), '電話': first('phone', 'contact:phone'), 'OSMの番号': ids,
                        '緯度': np.round(np.asarray(la, float), 7), '経度': np.round(np.asarray(lo, float), 7)})
    n0 = len(out)
    out = out[~out.duplicated(['OSMの番号']) | out['OSMの番号'].isna()].reset_index(drop=True)
    # 同じ名前・同じ種類が40m以内 → 店の点と建物の形の二重登録とみなして、先の1つだけ残す
    ok = (out['店名'].notna() & out['種類'].notna() & out['緯度'].notna()).to_numpy()
    drop = np.zeros(len(out), bool)
    if ok.sum() > 1:
        at = np.flatnonzero(ok)
        gid = out.loc[ok].groupby(['店名', '種類']).ngroup().to_numpy()
        for a, h in enumerate(tree(out['緯度'].to_numpy()[at], out['経度'].to_numpy()[at]).query_radius(np.radians(out.loc[ok, ['緯度', '経度']].to_numpy(float)), 40 / R)):
            if any(b < a and gid[b] == gid[a] and not drop[at[b]] for b in h):
                drop[at[a]] = True
    out = out[~drop].reset_index(drop=True)
    out = out[[c for c in out if c in ('店名', '種類', '緯度', '経度') or out[c].notna().any()]]
    S.osm_note = f'OpenStreetMap のデータとして読みました（{len(out):,}件' + (f'。二重の登録とみられる{n0 - len(out):,}件を除きました' if n0 > len(out) else '') + '）。'
    return out


def osm_json(raw):
    """Overpass の「raw OSM data」（JSON）を読む。ちがう形なら None"""
    try:
        j = json.loads(raw.decode('utf-8-sig'))
    except (UnicodeDecodeError, ValueError):
        return None
    if not isinstance(j, dict) or 'elements' not in j:
        return None
    if not j['elements']:
        raise ValueError('店が1件も入っていません。' + str(j.get('remark', '市区町村の名前と種類を確かめてください')))
    e = [(x, x if 'lat' in x else x.get('center', {})) for x in j['elements'] if x.get('tags')]
    e = [(x, p) for x, p in e if 'lat' in p]
    if not e:
        raise ValueError('位置の入った店がありません')
    return osm_table(pd.DataFrame([x['tags'] for x, _ in e]), [p['lat'] for _, p in e], [p['lon'] for _, p in e], [f'{x["type"]}/{x["id"]}' for x, _ in e])


def osm_query(pref, city, kinds):
    """Overpass turbo に渡す検索文"""
    q = lambda t: re.sub(r'["\\\\\[\];]', '', t.strip())
    tag = {}
    more = ''
    for n in kinds:
        if n in OSM:
            tag.setdefault(OSM[n][1], []).append(OSM[n][2])
        elif n in PRAY:
            more += f'  nwr["amenity"="place_of_worship"]["religion"="{PRAY[n][0]}"](area.a);\n'
        else:   # 飲食店は、料理のタグと、店名の両方で探す
            c, w = FOOD.get(n, ('', FAMILY))
            more += (f'  nwr["cuisine"~"{c}"](area.a);\n' if c else '') + f'  nwr["amenity"~"^(restaurant|fast_food)$"]["name"~"{w}"](area.a);\n'
    c = [re.escape(q(x)) for x in re.split(r'[,、\s]+', city.strip()) if q(x)]
    name = f'="{c[0]}"' if len(c) == 1 else '~"^(' + '|'.join(c) + ')$"'
    find = ''.join(f'  nwr["{k}"~"^({"|".join(v)})$"](area.a);\n' for k, v in tag.items()) + more if kinds else '  nwr["shop"](area.a);\n  nwr["amenity"~"^(' + '|'.join(v for g, k, v in OSM.values() if k == 'amenity' and g not in ('交通', '公共', '遊び・観光')) + ')$"](area.a);\n'
    return f'[out:json][timeout:90];\narea["name"="{q(pref)}"]["admin_level"="4"]->.p;\nrel["name"{name}]["boundary"="administrative"](area.p);\nmap_to_area->.a;\n(\n{find});\nout center;'


def osm_guide():
    st.markdown('店の場所は、OpenStreetMap から無料でダウンロードできます。市区町村と種類を選ぶと、検索のリンクができます。')
    a, b = st.columns(2)
    pref, city = a.text_input('都道府県', '東京都', key='osm:p'), b.text_input('市区町村', placeholder='例: 杉並区、中野区', key='osm:c')
    kinds = st.multiselect('店の種類（空なら、店・飲食・医療など全部）', KINDS, key='osm:k', help='ラーメン・神社・駅・公園なども選べます。文字を打つと探せます')
    if pref.strip() and city.strip():
        q = osm_query(pref, city, kinds)
        st.link_button('検索のページを開く（Overpass turbo）', 'https://overpass-turbo.eu/?Q=' + quote(q, safe=''))
        with st.expander('リンクで開けないとき（検索文）'):
            st.code(q, language=None)
    st.markdown('''1. 開いたページで「実行（Run）」を押す
2. 地図に点が出たら「エクスポート（Export）」を押す
3. 「GeoJSON」の「ダウンロード（download）」を押す
4. 保存したファイルを、上の「Upload」で選ぶ

政令市は「千葉市」のように市でも、「中央区」のように区でも選べます。「、」で区切ると、いくつかまとめて選べます。範囲の端では、となりの店が抜けて少なく見えるので、となりの市区町村も入れるのがおすすめです。広すぎると時間切れになるので、3つくらいまでにします。

データの出典: © OpenStreetMap contributors（[ODbL](https://www.openstreetmap.org/copyright)）。結果を資料に載せるときも、この出典を書きます。''')


# ---------- 道路（OpenStreetMap） ----------
# 車で走る道の種類と、信号待ちなどを入れた、おおよその平均の速さ（km/h）
CAR = {'motorway': 70, 'trunk': 30, 'primary': 25, 'secondary': 25, 'tertiary': 22, 'unclassified': 18, 'residential': 15, 'living_street': 10, 'service': 10, 'road': 15}
NO_ROAD = {'construction', 'proposed', 'platform', 'corridor', 'elevator', 'raceway', 'bus_guideway', 'abandoned', 'razed', 'no'}


def read_ways(raw, name, area=False):
    """道のデータ（Overpass turbo の GeoJSON か raw data）→ [(タグ, 座標の配列[経度,緯度])]。area=True なら商業地の区域も入れる"""
    if name.lower().endswith('.zip'):
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            n = next((n for n in z.namelist() if n.lower().endswith(('.json', '.geojson')) and not n.startswith('__MACOSX')), None)
            if n is None:
                raise ValueError('zipの中に GeoJSON がありません')
            raw = z.read(n)
    try:
        j = json.loads(raw.decode('utf-8-sig'))
    except (UnicodeDecodeError, ValueError):
        raise ValueError('GeoJSON として読めませんでした')
    out = []
    for x in j.get('elements', []):
        if x.get('type') == 'way' and x.get('geometry'):
            out.append((x.get('tags', {}), [(p['lon'], p['lat']) for p in x['geometry'] if p]))
    for f in j.get('features', []):
        g = f.get('geometry') or {}
        c = g.get('coordinates') or []
        for line in ([c] if g.get('type') == 'LineString' else c if g.get('type') == 'MultiLineString' else c[:1] if g.get('type') == 'Polygon' else []):
            out.append((f.get('properties') or {}, line))
    out = [(t, np.array([p[:2] for p in c], float)) for t, c in out if (t.get('highway') and t['highway'] not in NO_ROAD or area and t.get('landuse') == 'retail') and len(c) > 1]
    if not out:
        raise ValueError('道路が入っていません。店のデータではなく、この画面のリンクから作った道路のデータを選んでください')
    return out


def way_rule(t, mode, fast):
    """この道を通れるか → (行き, 帰り, 速さkm/h)。通れないときは None"""
    h = t['highway'].replace('_link', '')
    acc = t.get('access')
    if mode == '車':
        if h not in CAR or (h == 'motorway' and not fast):
            return None
        if any(t.get(k) in ('no', 'private') for k in ('motor_vehicle', 'motorcar', 'vehicle')) or (acc in ('no', 'private') and t.get('motor_vehicle') not in ('yes', 'designated')):
            return None
    else:
        me = 'foot' if mode == '徒歩' else 'bicycle'
        ok = t.get(me) in ('yes', 'designated', 'permissive')
        if h in ('motorway',) or t.get('motorroad') == 'yes' or t.get(me) == 'no' or (acc in ('no', 'private') and not ok):
            return None
        if mode == '自転車' and h in ('steps', 'footway', 'pedestrian') and not ok:
            return None
    one = t.get('oneway')
    if one is None and (t.get('junction') in ('roundabout', 'circular') or h == 'motorway'):
        one = 'yes'
    if mode == '徒歩' or (mode == '自転車' and t.get('oneway:bicycle') == 'no'):
        one = None
    return one != '-1', one not in ('yes', '1', 'true'), CAR.get(h, 10)


def road_graph(roads, mode, fast=False, like=False):
    """道路 → つながりの表。重みは、徒歩・自転車は長さ(m)、車は時間(秒)"""
    from scipy.sparse import coo_matrix
    from scipy.sparse.csgraph import connected_components
    A, B, F1, F2, V, Q = [], [], [], [], [], []
    for t, c in roads:
        k = way_rule(t, mode, fast)
        if k:
            n = len(c) - 1
            A.append(c[:-1]); B.append(c[1:])
            F1.append(np.full(n, k[0])); F2.append(np.full(n, k[1])); V.append(np.full(n, k[2], float))
            Q.append(np.full(n, .6 if like and (t['highway'] in ('pedestrian', 'living_street') or street_kind(t) != 'ふつうの道') else 1.))   # 優先する道は、4割短いとみなして選ぶ
    if not A:
        raise ValueError(f'{mode}で通れる道がありません')
    a, b, f1, f2, v = np.concatenate(A), np.concatenate(B), np.concatenate(F1), np.concatenate(F2), np.concatenate(V)
    m = dist_m(a[:, 1], a[:, 0], b[:, 1], b[:, 0])
    # 長い直線の途中にも点を置く（店を、道の途中に結びつけられるように）
    k = np.maximum(np.ceil(m / 30).astype(int), 1)
    at = np.repeat(np.arange(len(a)), k)
    i = np.arange(len(at)) - np.repeat(np.cumsum(k) - k, k)
    p, q = a[at] + (b - a)[at] * (i / k[at])[:, None], a[at] + (b - a)[at] * ((i + 1) / k[at])[:, None]
    q[i + 1 == k[at]] = b[at[i + 1 == k[at]]]
    code = lambda x: np.round(x[:, 1] * 1e7).astype(np.int64) * 4_000_000_000 + np.round(x[:, 0] * 1e7).astype(np.int64)
    u, first, inv = np.unique(np.r_[code(p), code(q)], return_index=True, return_inverse=True)
    xy = np.r_[p, q][first]
    s, e = inv[:len(p)], inv[len(p):]
    w = np.maximum(m[at] / k[at], .01)
    if mode == '車':
        w = w / (v[at] / 3.6)
    w = w * np.concatenate(Q)[at]
    f1, f2 = f1[at], f2[at]
    I, J, W = np.r_[s[f1], e[f2]], np.r_[e[f1], s[f2]], np.r_[w[f1], w[f2]]
    o = np.lexsort((W, J, I))   # 同じ2点を結ぶ道が2本あるときは、短い方だけ残す
    I, J, W = I[o], J[o], W[o]
    keep = np.r_[True, (I[1:] != I[:-1]) | (J[1:] != J[:-1])]
    G = coo_matrix((W[keep], (I[keep], J[keep])), shape=(len(u), len(u))).tocsr()
    _, lab = connected_components(G, directed=True, connection='strong')   # 行き止まりの切れはしに結びつけないように、一番大きいつながりだけ使う
    return {'G': G, 'xy': xy, 'main': np.flatnonzero(lab == np.bincount(lab).argmax())}


def dist_m(la1, lo1, la2, lo2):
    a, b, c, d = [np.radians(np.asarray(v, float)) for v in (la1, lo1, la2, lo2)]
    return 2 * R * np.arcsin(np.sqrt(np.clip(np.sin((c - a) / 2) ** 2 + np.cos(a) * np.cos(c) * np.sin((d - b) / 2) ** 2, 0, 1)))


def best_order(D, end):
    """0番から出て全部を1回ずつ回る、一番短い順番。end: 'back'=0番に戻る、None=どこで終わってもよい、番号=そこで終わる"""
    n = len(D)
    if n <= 2:
        return list(range(n))
    fin = D[:, 0] if end == 'back' else np.zeros(n) if end is None else np.where(np.arange(n) == end, 0, np.inf)
    if n <= 13:   # 12か所までは、全部の順番を調べたのと同じ答え（動的計画法）
        m = n - 1
        C, P = np.full((1 << m, m), np.inf), np.full((1 << m, m), -1)
        for k in range(m):
            C[1 << k, k] = D[0, k + 1]
        E = D[1:, 1:]
        for b in range(1, 1 << m):
            for k in range(m):
                if b >> k & 1 and b != 1 << k:
                    t = C[b ^ (1 << k)] + E[:, k]
                    P[b, k] = t.argmin()
                    C[b, k] = t[P[b, k]]
        b = (1 << m) - 1
        k, o = int((C[b] + fin[1:]).argmin()), []
        while k >= 0:
            o.append(k + 1)
            b, k = b ^ (1 << k), int(P[b, k])
        return [0] + o[::-1]
    # 13か所からは、近い順の並びをいくつも作り、入れかえて短くなる間くり返す
    cost = lambda T: D[T[:, :-1], T[:, 1:]].sum(1) + fin[T[:, -1]]
    fixed = isinstance(end, int)
    best, low = None, np.inf
    for first in range(1, n):
        if first == end:
            continue
        o, left = [0, first], set(range(1, n)) - {first} - ({end} if fixed else set())
        while left:
            k = min(left, key=lambda j: D[o[-1], j])
            o.append(k)
            left.remove(k)
        o = np.array(o + ([end] if fixed else []))
        c = cost(o[None])[0]
        z = n - 1 if fixed else n
        while True:
            T = [np.r_[o[:i], o[i:j + 1][::-1], o[j + 1:]] for i in range(1, z) for j in range(i + 1, z)]
            for size in (1, 2, 3):   # 1〜3か所のまとまりを、別の場所に移す
                for i in range(1, z - size + 1):
                    rest, part = np.r_[o[:i], o[i + size:]], o[i:i + size]
                    T += [np.r_[rest[:j], part, rest[j:]] for j in range(1, z - size + 1) if j != i]
            T = np.array(T)
            e = cost(T)
            k = e.argmin()
            if not e[k] < c - 1e-6:
                break
            o, c = T[k], e[k]
        if c < low:
            best, low = o.tolist(), c
    return best


def best_set(D, k, group=None):
    """0番から出て最後の番号で終わる間に、k か所を回る。合計が一番短くなる組み合わせ → 選んだ番号（回る順）
    group: 1番からの場所の種類の番号。これを渡すときの k は、種類ごとの数のリスト"""
    z = len(D) - 1
    free = np.arange(1, z)
    gr = np.r_[-1, np.zeros(z - 1, int) if group is None else np.asarray(group), -1]
    want = np.minimum(np.atleast_1d(k), np.bincount(gr[1:z], minlength=np.size(k)))
    k = int(want.sum())

    def insert(p):
        """道順 p に、入れても一番のびない1か所を足す"""
        left = want - np.bincount(gr[p[1:-1]], minlength=len(want))   # 種類ごとの、あと何か所
        out = free[~np.isin(free, p) & (left[gr[free]] > 0)]
        a, b = p[:-1], p[1:]
        c = D[a][:, out] + D[out][:, b].T - D[a, b][:, None]
        i, j = np.unravel_index(c.argmin(), c.shape)
        return np.r_[p[:i + 1], out[j], p[i + 1:]]
    cost = lambda p: D[p[:-1], p[1:]].sum()

    def turn(p):
        """途中を裏返したり、1か所を別の位置に移したりして、短くなる間くり返す"""
        while len(p) > 4:
            n = len(p)
            T = [np.r_[p[:i], p[i:j + 1][::-1], p[j + 1:]] for i in range(1, n - 1) for j in range(i + 1, n - 1)]
            for i in range(1, n - 1):
                q = np.delete(p, i)
                T += [np.insert(q, j, p[i]) for j in range(1, n - 1) if j != i]
            T = np.array(T)
            c = D[T[:, :-1], T[:, 1:]].sum(1)
            if not c.min() < cost(p) - 1e-6:
                break
            p = T[c.argmin()]
        return p
    # どの場所も1回ずつ「最初の1か所」にして道順を作り、良いものだけを、場所の入れかえでさらに短くする
    P = []
    for c in free[want[gr[free]] > 0]:
        p = np.array([0, c, z])
        while len(p) < k + 2:
            p = insert(p)
        P.append((cost(p), tuple(p)))
    best, low = None, np.inf
    for _, p in sorted(set(P))[:40 if group is None else 80]:
        p = turn(np.array(p))
        while True:
            c0 = cost(p)
            q = min((insert(np.delete(p, i)) for i in range(1, len(p) - 1)), key=cost)
            q = turn(q)
            if not cost(q) < c0 - 1e-6:
                break
            p = q
        if cost(p) < low:
            best, low = p, cost(p)
    return best[1:-1].tolist()


def road_query(la, lo, mode):
    """回る場所を囲む範囲の道路をダウンロードする検索文"""
    p = .005 + .1 * max(np.ptp(la), np.ptp(lo))
    box = ','.join(f'{v:.4f}' for v in (la.min() - p, lo.min() - p, la.max() + p, lo.max() + p))
    f = '["highway"~"^(' + '|'.join(CAR) + ')(_link)?$"]' if mode == '車' else '["highway"]["highway"!~"^(motorway|motorway_link|' + '|'.join(sorted(NO_ROAD)) + ')$"]'
    return f'[out:json][timeout:90];\nway{f}({box});\nout geom;'


def sample_roads():
    # 架空の道路（約300mおきの格子。1つの川があり、橋は3本だけ）
    y, x = np.round(np.arange(35.63, 35.755, .0027), 6), np.round(np.arange(139.60, 139.80, .0033), 6)
    river = 139.6825
    out = [({'highway': 'residential' if k % 4 else 'primary'}, np.c_[np.full(len(y), v), y]) for k, v in enumerate(x)]
    for k, v in enumerate(y):
        for part in ([x] if k in (8, 22, 36) else [x[x < river], x[x > river]]):
            out.append(({'highway': 'residential' if k % 4 else 'primary'}, np.c_[part, np.full(len(part), v)]))
    return out


def estat(d):
    """e-Stat の統計データは見出しが2行（記号の行と日本語の行）あるので、日本語の方を列名にする。ほかのCSVはそのまま返す"""
    if 'KEY_CODE' not in map(str, d.columns) or d.empty or pd.notna(d['KEY_CODE'].iloc[0]) and str(d['KEY_CODE'].iloc[0]).strip():
        return d
    names, seen = [], {}
    for c, v in zip(d.columns, d.iloc[0]):
        n = re.sub(r'\s+', '', str(v)) if pd.notna(v) and str(v).strip() else str(c)
        seen[n] = seen.get(n, 0) + 1
        names.append(n if seen[n] == 1 else f'{n}_{seen[n]}')
    d = d.iloc[1:].set_axis(names, axis=1).reset_index(drop=True)
    for c in d:
        if c not in ('KEY_CODE', 'HTKSAKI', 'GASSAN'):   # 「*」（非公開）は欠損にする
            v = pd.to_numeric(d[c], errors='coerce')
            if v.notna().any():
                d[c] = v
    d['KEY_CODE'] = clean_code(d['KEY_CODE']).astype(object)
    return d


def read_any(raw, name):
    """表の形にそろえて返す。区域のデータは中の1点を位置とし、形は S.poly に残せるように2つ目で返す"""
    if name.lower().endswith('.zip'):
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            files = [n for n in z.namelist() if not n.startswith('__MACOSX')]
            if not any(n.lower().endswith(('.shp', '.geojson', '.gpkg')) for n in files):
                t = [n for n in files if n.lower().endswith(('.csv', '.txt'))]
                if not t:
                    raise ValueError('zipの中に、読めるファイル（shp・geojson・csv・txt）がありません')
                raw, name = z.read(t[0]), t[0]
    if name.lower().endswith(('.csv', '.txt', '.xlsx')):
        return estat(read_table(raw, name)), None
    if name.lower().endswith(('.json', '.geojson')):
        d = osm_json(raw)
        if d is not None:
            return d, None
    g = read_geo(raw, name)
    if is_osm(g.columns) and not g.empty:
        p = g.geometry.representative_point()
        ids = next((g[c].astype(object) for c in ('@id', 'osm_id') if c in g), pd.Series([None] * len(g), dtype=object))
        return osm_table(pd.DataFrame(g.drop(columns='geometry')), p.y, p.x, ids.to_numpy()), None
    p = g.geometry.representative_point()
    d = pd.DataFrame(g.drop(columns='geometry')).assign(緯度=p.y, 経度=p.x)
    if 'S12_001' in d:   # 国土数値情報の駅別乗降客数は、記号の列名を分かる名前に変え、使わない確認用の列は外す
        year = {f'S12_{9 + 4 * k:03}': f'乗降客数_{2011 + k}' for k in range(30)}
        d = d.rename(columns={'S12_001': '駅名', 'S12_002': '運営会社', 'S12_003': '路線名', **year})
        d = d.rename(columns={'S12_001g': '駅グループ'})
        d = d[[c for c in d if not str(c).startswith('S12_')]]
    elif 'P11_001' in d:   # 国土数値情報のバス停。系統の列が何十もあるので、数だけにまとめる
        old = pd.to_numeric(d['P11_002'], errors='coerce').notna().mean() > .5   # 2010年版は、2列目がバスの区分
        line = [c for c in d if re.fullmatch('P11_004_\\d+' if old else 'P11_003_\\d+', str(c))]
        firm = next((c for c in d if str(c).startswith('P11_003_')), 'P11_002') if old else 'P11_002'
        t = d[line].astype('string').apply(lambda x: x.str.strip()) if line else pd.DataFrame(index=d.index)
        d = pd.DataFrame({'バス停名': d['P11_001'], '事業者': d[firm], '系統の数': (t.notna() & (t != '') & (t != 'None')).sum(axis=1).astype(int), '緯度': d['緯度'], '経度': d['経度']})
    return d, g if g.geom_type.str.contains('Polygon').any() else None


def merge_files(T):
    """読んだファイル [(名前, 表)] を1つの表にまとめる → 表・お知らせ"""
    T = [(re.sub(r'\.[^.]+$', '', n), d.rename(columns=lambda c: str(c).strip()).reset_index(drop=True)) for n, d in T]
    note = '、'.join(f'{n} {len(d):,}件' for n, d in T)
    if len({tuple(d.columns) for _, d in T}) == 1:   # 同じ形（県ごとに分かれた統計など）は、そのまま縦につなぐ
        out = pd.concat([d if '元のファイル' in d else d.assign(元のファイル=n) for n, d in T], ignore_index=True)
    else:
        P = []
        for n, d in T:
            y, x = guess(d, ['緯度', 'latitude', 'lat', 'y'], 20, 47), guess(d, ['経度', 'longitude', 'lon', 'lng', 'x'], 120, 155)
            if not (y and x):
                if any(mesh_level(d[c]) for c in d):
                    raise ValueError(f'「{n}」はメッシュの統計なので、店や駅とは1つの表にできません。店や駅だけをここで選び、統計は「人口と店」の画面で選んでください')
                raise ValueError(f'「{n}」に緯度・経度の列がないので、まとめられません。住所だけの表は、1つだけ選んで「住所から位置」で緯度・経度を付け、CSVで保存してから選んでください')
            la, lo = to_deg(d[y]), to_deg(d[x])
            who = next((c for c in d if re.search('店名|駅名|施設名|名称|名前', c)), None) or next((c for c in d if re.search('名$|name', c, re.I)), None)
            kind = next((c for c in ('種類', '業種', '分類') if c in d), None)
            base = '駅' if '駅名' in d else n   # 種類の列が無いファイルは、ファイルの名前を種類にする
            title = d[who].astype('string') if who else pd.Series([f'{n}{i + 1}' for i in range(len(d))], dtype='string')
            if '駅名' in d:
                title = title.where(title.isna() | title.str.endswith('駅'), title + '駅')
            head = pd.DataFrame({'名前': title.astype(object).where(title.notna(), None), '種類': d[kind].astype(object).where(d[kind].notna(), base) if kind else base, '緯度': la, '経度': lo})
            P.append(head.join(d.drop(columns=[c for c in {y, x, who, kind, '名前', '種類', '緯度', '経度'} if c in d])).assign(元のファイル=d['元のファイル'] if '元のファイル' in d else n))
        out = pd.concat(P, ignore_index=True)
    if 'OSMの番号' in out:   # 同じ店が両方のファイルに入っていたら、1つにする
        dup = out['OSMの番号'].notna() & out.duplicated('OSMの番号')
        if dup.any():
            note += f'。両方に入っていた{int(dup.sum()):,}件は1つにしました'
        out = out[~dup].reset_index(drop=True)
    out = out[[c for c in out if c != '元のファイル'] + ['元のファイル']]
    return out, f'{len(T)}つのファイルを1つの表にまとめました（{note}）。'


# ---------- ボタンで読み込むデータ（プリセット） ----------
PREF_NAME = ['北海道', '青森県', '岩手県', '宮城県', '秋田県', '山形県', '福島県', '茨城県', '栃木県', '群馬県', '埼玉県', '千葉県', '東京都', '神奈川県', '新潟県', '富山県', '石川県', '福井県', '山梨県', '長野県', '岐阜県', '静岡県', '愛知県', '三重県',
             '滋賀県', '京都府', '大阪府', '兵庫県', '奈良県', '和歌山県', '鳥取県', '島根県', '岡山県', '広島県', '山口県', '徳島県', '香川県', '愛媛県', '高知県', '福岡県', '佐賀県', '長崎県', '熊本県', '大分県', '宮崎県', '鹿児島県', '沖縄県']


@st.cache_data(ttl=7 * 24 * 3600, max_entries=20, show_spinner='ダウンロードしています…')
def fetch(url):
    """公式サイトから1つだけ取る。同じものは1週間、取り直さない"""
    q = urllib.request.Request(url, headers={'User-Agent': 'streamlit-gis-app'})
    with urllib.request.urlopen(q, timeout=90) as f:
        raw = f.read(200_000_001)
    if len(raw) > 200_000_000 or raw[:300].lstrip().lower().startswith((b'<!doctype', b'<html')) or not raw:
        raise ValueError('データではないページが返ってきました')
    return raw


def on_disk(word):
    """data フォルダの中の、名前に word が入ったファイル"""
    if not DATA_DIR:
        return []
    d = os.path.join(os.path.dirname(os.path.abspath(__file__)), DATA_DIR)
    if not os.path.isdir(d):
        return []
    return [(n, open(os.path.join(d, n), 'rb').read()) for n in sorted(os.listdir(d)) if word.lower() in n.lower() and n.lower().endswith(('.zip', '.csv', '.txt', '.geojson'))]


def fail(e, page, word):
    st.error(f'自動で読み込めませんでした（{e}）。サイトが混んでいるか、場所が変わったのかもしれません。[公式のページ]({page})からダウンロードして、「ファイルを選ぶ」で使ってください。zipを {DATA_DIR or "data"} フォルダに置くと、次からはそこから読みます（名前に「{word}」が入ったもの）。')
    st.stop()


def one_station(d):
    """路線ごとに分かれた駅を、1つの駅につき1行にまとめる（乗降客数は合計）"""
    year = sorted((c for c in d if re.fullmatch(r'乗降客数_\d{4}', str(c)) and pd.to_numeric(d[c], errors='coerce').fillna(0).gt(0).any()), reverse=True)
    if '駅名' not in d or not year:
        raise ValueError('駅別乗降客数のデータではありません')
    v = year[0]
    d = d.assign(**{v: pd.to_numeric(d[v], errors='coerce').fillna(0)})
    d['_g'] = d['駅グループ'].astype(str) if '駅グループ' in d else d['駅名'].astype(str) + d['緯度'].round(2).astype(str) + d['経度'].round(2).astype(str)
    pos = d.groupby('_g', sort=False)[['緯度', '経度']].mean()
    word = lambda x: '・'.join(dict.fromkeys(x.dropna().astype(str)))
    txt = d.groupby('_g', sort=False).agg(駅名=('駅名', 'first'), 路線名=('路線名', word), 運営会社=('運営会社', word))
    # 同じ会社の別の路線の行に、同じ人数が入っていることがあるので、二重に足さない
    num = d.drop_duplicates(['_g', '運営会社', v]).groupby('_g', sort=False)[v].sum()
    out = txt.join(num).join(pos).reset_index(drop=True)
    out.insert(1, '種類', '駅')
    return out


def load_station():
    if 'pre_eki' not in S:
        try:
            f = on_disk('S12') or [('S12.zip', fetch(URL_STATION))]
            S.pre_eki = one_station(read_any(f[-1][1], f[-1][0])[0])
        except Exception as e:
            fail(e, 'https://nlftp.mlit.go.jp/ksj/gml/datalist/KsjTmplt-S12-2024.html', 'S12')
    return S.pre_eki


def load_bus(pref):
    code = f'{PREF_NAME.index(pref) + 1:02}'
    if S.get('pre_bus_id') != code:
        try:
            f = [x for x in on_disk('P11') if f'_{code}' in x[0]] or [('P11.zip', fetch(URL_BUS.format(pref=code)))]
            d = read_any(f[-1][1], f[-1][0])[0]
            d.insert(1, '種類', 'バス停')
            S.pre_bus, S.pre_bus_id = d, code
        except Exception as e:
            fail(e, 'https://nlftp.mlit.go.jp/ksj/gml/datalist/KsjTmplt-P11-2022.html', f'P11-22_{code}')
    return S.pre_bus


def in_box(d, pad=.02):
    """今の表のまわり（約2km外まで）だけにする"""
    b = S.get('box')
    return d if b is None else d[d['緯度'].between(b[0] - pad, b[1] + pad) & d['経度'].between(b[2] - pad, b[3] + pad)].reset_index(drop=True)


def pop_codes(la, lo):
    """今の表がかかる、1次メッシュ（約80km四方）の番号"""
    ok = np.isfinite(la) & np.isfinite(lo)
    p = .012   # 端のとなりのメッシュも入るように、少し広げる
    i, j = mesh_index(np.r_[la[ok] - p, la[ok] - p, la[ok] + p, la[ok] + p], np.r_[lo[ok] - p, lo[ok] + p, lo[ok] - p, lo[ok] + p], 4)
    return sorted(set(index_to_code(i, j, 4)))


def load_pop(codes):
    """今の表のある場所の人口（500mメッシュ）を読む"""
    f = on_disk('T001141')
    if f:
        return read_stats(f)
    if len(codes) > 9:
        raise ValueError(f'データの範囲が広すぎます（約80km四方の区画が{len(codes)}個）。9個までにしてください')
    got, bad = [], []
    for c in codes:
        try:
            got.append((f'{c}.zip' if (raw := fetch(URL_POP.format(code=c)))[:2] == b'PK' else f'{c}.txt', raw))
        except Exception as e:
            bad.append((c, e))   # 海だけの区画には、ファイルが無いことがある
    if not got:
        raise ValueError(bad[0][1])
    if bad:
        st.caption(f'人口のファイルが取れなかった区画: {"、".join(c for c, _ in bad)}（海だけの区画なら、問題ありません）')
    return read_stats(got)


def pop_source(la, lo, key):
    """人口などのメッシュ統計を用意する → 表・桁数"""
    if st.checkbox('サンプルの人口を使う（架空）', value=S.name.startswith('サンプル'), key=f'{key}:s'):
        return sample_stats()
    if st.radio('人口のデータ', ['自動で読み込む（国勢調査2020年）', 'ファイルを選ぶ'], horizontal=True, key=f'{key}:src').startswith('自動'):
        codes = pop_codes(la, lo)
        if not set(codes) <= set(S.get('pre_pop_id') or []):
            need(st.button('この場所の人口を読み込む', type='primary', key=f'{key}:go'), 'ボタンを押すと、今の表がある場所の人口（500mメッシュ）を、e-Stat から取ってきます')
            try:
                S.pre_pop, S.pre_pop_id = load_pop(codes), codes
            except Exception as e:
                fail(e, 'https://www.e-stat.go.jp/gis/statmap-search?page=1&type=1', 'T001141')
            st.rerun()   # 読み込みのボタンを消して、結果を出す
        st.caption('出典: 国勢調査 2020年（e-Stat）')
        return S.pre_pop
    with st.expander('e-Stat からのダウンロード方法（無料）'):
        st.markdown('''1. [e-Stat の統計データダウンロード](https://www.e-stat.go.jp/gis/statmap-search?page=1&type=1)を開く
2. 「国勢調査」→ 2020年 →「4次メッシュ（500mメッシュ）」→「人口及び世帯」を選ぶ
3. 使う都道府県（または1次メッシュ）のファイルをダウンロードする
4. zipのまま、下で選ぶ。範囲が分かれているときは、いくつでも選べる

「境界データ」は選びません。経済センサスのメッシュ統計（事業所数・従業者数）も使えます。''')
    fs = st.file_uploader('e-Stat のメッシュ統計（zip・txt・csv、いくつでも）', type=['zip', 'txt', 'csv'], accept_multiple_files=True, key=f'{key}:up')
    need(fs, 'ファイルを選んでください')
    k = tuple(f.file_id for f in fs)
    if S.get('pop_id') != k:
        try:
            S.pop_t, S.pop_id = read_stats([(f.name, f.getvalue()) for f in fs]), k
        except Exception as e:
            st.error(f'読み込めませんでした: {e}')
            st.stop()
    return S.pop_t


def preset_box():
    """最初の画面の「駅・バス停をボタンで読み込む」"""
    what = st.radio('読み込むもの', ['駅（1日の乗降客数つき）', 'バス停（乗降の人数は無し）'], horizontal=True, key='pre:w')
    bus = what.startswith('バス')
    pref = st.selectbox('都道府県', PREF_NAME, index=12, key='pre:p') if bus else None
    if bus:
        st.caption('バス停ごとの乗降客数は、全国でそろった公開データが見当たらないため、場所と系統の数だけです。')
    a, b = st.columns(2)
    add = 'df' in S and a.button('今の表に足す（今の表のまわりだけ）', key='pre:a')
    only = b.button('これだけを読む' + ('' if bus else '（全国）'), key='pre:o')
    if add or only:
        d, n = (load_bus(pref), 'バス停') if bus else (load_station(), '駅')
        if add:
            d = in_box(d)
            need(len(d), f'今の表のまわりに{n}がありません')
            try:
                t, note = merge_files([(S.name, S.df), (n, d)])
            except ValueError as e:
                st.error(str(e))
                st.stop()
            load(t, f'{S.name} ＋ {n}')
        else:
            load(d.copy(), n)
            note = f'{n}を読み込みました（{len(d):,}件）。'
        S.poly, S.msg = None, note
        st.rerun()
    st.caption('出典: 国土交通省 国土数値情報（駅別乗降客数・バス停留所）を加工して使用。駅は、路線や会社ごとの行を1つにまとめ、人数を合計しています。乗りかえた人は、2回数えられていることがあります。')


def second(key, label, sample):
    """2つ目のデータ（施設など）を選ぶ → 表・緯度・経度"""
    use = st.checkbox('サンプルを使う（架空）', key=f'{key}:s', value=S.name.startswith('サンプル'))
    way = '' if use else st.radio('読み込み方', ['ファイルを選ぶ', '駅を自動で読み込む', 'バス停を自動で読み込む'], horizontal=True, key=f'{key}:src2')
    if use:
        d = sample()
    elif way.startswith('駅'):
        d = in_box(load_station())
    elif way.startswith('バス'):
        d = in_box(load_bus(st.selectbox('都道府県', PREF_NAME, index=12, key=f'{key}:pref')))
    else:
        up = st.file_uploader(label, type=TYPES, key=f'{key}:up')
        need(up, 'ファイルを選んでください')
        try:
            d = read_any(up.getvalue(), up.name)[0]
        except Exception as e:
            st.error(f'読み込めませんでした: {e}')
            st.stop()
        d.columns = [str(c).strip() for c in d.columns]
    peek(d, '2つ目のデータ')
    with st.expander('2つ目のデータの位置'):
        la, lo = locate(d, key + '|'.join(d.columns)[:300])
    ok = np.isfinite(la) & np.isfinite(lo)
    need(ok.any(), '2つ目のデータの位置が読めません。「2つ目のデータの位置」で列を選び直してください')
    st.caption(f'2つ目のデータ: {len(d):,}件' + (f'（位置が読めない {int((~ok).sum()):,}件を除く）' if not ok.all() else ''))
    return d[ok].reset_index(drop=True), la[ok], lo[ok]


# ---------- 地図 ----------
def short(v):
    return f'{v:,.0f}' if abs(v) >= 1000 else f'{v:,.4g}'


def colors_for(s):
    """列の値 → 色と凡例。数値は5段階（件数が均等）、文字は多い順に8色"""
    if s is None:
        return [PAL[0]], []
    if pt.is_numeric_dtype(s) and not pt.is_bool_dtype(s) and s.nunique() > 8:
        q = np.unique(np.nanquantile(s.astype(float), np.linspace(0, 1, 6)))
        k = np.clip(np.searchsorted(q, s.astype(float), side='right') - 1, 0, max(len(q) - 2, 0))
        ramp = [RAMP[i] for i in np.linspace(0, 4, max(len(q) - 1, 1)).round().astype(int)]
        leg = [(ramp[i], f'{short(q[i])}〜{short(q[i + 1])}') for i in range(len(q) - 1)]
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
    st.pydeck_chart(pdk.Deck(layers, initial_view_state=view, map_style=map_style(BG), tooltip={'text': '{tip}'}), height=height)
    if BG in GSI:
        st.caption('背景: [地理院タイル](https://maps.gsi.go.jp/development/ichiran.html)（国土地理院）に、データを重ねて表示')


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


def sample_addr():
    # 役所の住所（実在・公開の情報）と、うまくいかない例
    return pd.DataFrame({'名前': ['杉並区役所', '新宿区役所', '渋谷区役所', '武蔵野市役所', '番地のまちがい', '都道府県なし', '区だけ', '空欄', '住所ではない'],
                         '住所': ['〒166-8570 東京都杉並区阿佐谷南１－１５－１', '東京都新宿区歌舞伎町1-4-1', '東京都渋谷区宇田川町1-1 渋谷区役所', '東京都武蔵野市緑町2-2-28', '東京都杉並区阿佐谷南1-999-1', '中央区中央1-1', '杉並区', None, 'あああああ']})


def sample_isj():
    # 位置参照情報（街区レベル）と同じ形の、ごく小さい見本
    t = '都道府県名,市区町村名,大字・丁目名,小字・通称名,街区符号・地番,緯度,経度\n'
    for v in ['東京都,杉並区,阿佐谷南一丁目,,15,35.699203,139.636505', '東京都,杉並区,阿佐谷南一丁目,,16,35.703033,139.643189', '東京都,新宿区,歌舞伎町一丁目,,4,35.693535,139.703476', '東京都,渋谷区,宇田川町,,1,35.663475,139.697189',
              '東京都,武蔵野市,緑町二丁目,,2,35.717499,139.566452', '千葉県,千葉市中央区,中央一丁目,,1,35.610809,140.120682', '神奈川県,相模原市中央区,中央一丁目,,1,35.575169,139.366974', '静岡県,浜松市中央区,中央一丁目,,1,34.712814,137.734573']:
        t += v + '\n'
    return t.encode()


def sample_second():
    r = np.random.default_rng(5)
    return pd.DataFrame({'施設名': [f'駅{i + 1:02}' for i in range(25)], '緯度': r.uniform(35.64, 35.75, 25).round(6), '経度': r.uniform(139.62, 139.79, 25).round(6), '乗降客数': r.gamma(2, 40000, 25).round()})


def sample_poly():
    import geopandas as gpd
    from shapely.geometry import box
    return gpd.GeoDataFrame({'区域名': [f'区域{c}{r + 1}' for r in range(3) for c in 'ABC']},
                            geometry=[box(139.61 + .06 * c, 35.62 + .045 * r, 139.67 + .06 * c, 35.665 + .045 * r) for r in range(3) for c in range(3)], crs=4326)


# ---------- 0. データの中身 ----------
def column_table(df):
    """列ごとの 種類・欠損・値の種類・範囲・例 の表"""
    num, date, cat = cols_of(df)
    rows = []
    for c in df:
        s, x = df[c], df[c].dropna()
        k = 'メッシュコード' if mesh_level(s) else '日付' if c in date else 'ID候補' if is_id_like(s) else '数値' if c in num else '文字'
        rng = f'{x.min():,.6g} 〜 {x.max():,.6g}' if k == '数値' and len(x) else ''
        rows.append({'列': str(c), '種類': k, '欠損': int(s.isna().sum()), '欠損(%)': round(s.isna().mean() * 100, 1), '値の種類': x.astype(str).nunique(), '範囲': rng,
                     '例': ' / '.join(v[:30] for v in x.astype(str).unique()[:3])})
    return pd.DataFrame(rows)


def peek(df, title):
    """2つ目のデータの中身を、その場で見る"""
    with st.expander(f'{title}の中身を見る（{len(df):,}行 × {df.shape[1]}列）'):
        show(column_table(df), hide_index=True)
        show(df.head(100))


def page_data(df, la, lo):
    ok = np.isfinite(la) & np.isfinite(lo)
    metrics([('行数', f'{len(df):,}'), ('列数', df.shape[1]), ('欠損のある列', int(df.isna().any().sum())), ('同じ内容の行', f'{int(df.astype(str).duplicated().sum()):,}'), ('位置なし', f'{int((~ok).sum()):,}')])
    a, b, c = st.tabs(['表を見る', '列の一覧', '値の内訳'])
    with a:
        q = st.text_input('文字で探す（どの列でも）', placeholder='例: 杉並')
        col = st.selectbox('列でしぼり込む', ['（しぼり込まない）'] + list(df.columns))
        m = np.ones(len(df), bool)
        if q.strip():
            w = unicodedata.normalize('NFKC', q.strip()).lower()
            m &= np.logical_or.reduce([df[x].astype('string').fillna('').str.normalize('NFKC').str.lower().str.contains(w, regex=False).to_numpy(bool) for x in df])
        if col in df:
            s = df[col]
            how = st.radio('条件', ['範囲・値を選ぶ', '欠損だけ', '欠損以外'], horizontal=True)
            if how != '範囲・値を選ぶ':
                m &= (s.isna() if how == '欠損だけ' else s.notna()).to_numpy()
            elif pt.is_numeric_dtype(s) and not pt.is_bool_dtype(s) and s.notna().any() and s.nunique() > 10:
                x, y = st.columns(2)
                lo_ = x.number_input('以上', value=float(s.min()), key=f'd:lo:{col}')
                hi_ = y.number_input('以下', value=float(s.max()), key=f'd:hi:{col}')
                m &= s.between(lo_, hi_).to_numpy(bool)
            else:
                t = s.astype('string')
                v = st.multiselect('値（多い順に500まで。空ならすべて）', t.value_counts().index[:500].tolist(), key=f'd:v:{col}')
                if v:
                    m &= t.isin(v).to_numpy(bool)
        d = df[m]
        st.write(f'**{len(d):,}行** / {len(df):,}行')
        if len(d) > 1000:
            st.caption('表には最初の1,000行を出しています。列名を押すと並べ替えられます（出ている1,000行の中だけ）。')
        show(d.head(1000))
        if m.sum() and (ok & m).any() and not m.all():
            if st.checkbox('この行だけを地図で見る'):
                draw([points(la[m], lo[m], [PAL[0]], tips(d, list(d.columns)[:8]))], la[m], lo[m], 380)
        download(d, 'filtered.csv', 'この行をCSVで保存')
    with b:
        show(column_table(df), hide_index=True)
        num = [x for x in cols_of(df)[0] if not mesh_level(df[x])]
        if num:
            st.write('**数値の統計量**')
            t = df[num].astype(float).describe().T.set_axis(['件数', '平均', '標準偏差', '最小', '25%', '中央値', '75%', '最大'], axis=1)
            show(t.round(3))
    with c:
        x = st.selectbox('見る列', list(df.columns))
        s = df[x]
        if pt.is_numeric_dtype(s) and not pt.is_bool_dtype(s) and s.nunique() > 10:
            v = s.dropna().astype(float)
            h, e = np.histogram(v, bins=20)
            chart(alt.Chart(pd.DataFrame({'a': e[:-1], 'b': e[1:], '件数': h})).mark_bar(color=BLUE).encode(x=alt.X('a:Q', bin='binned', title=str(x), scale=alt.Scale(zero=False)), x2='b:Q', y='件数:Q'), 220)
        v = s.astype('string').fillna('（欠損）').value_counts()
        show(pd.DataFrame({'値': v.index, '件数': v.values, '割合(%)': (v.values / len(df) * 100).round(1)}).head(1000), hide_index=True)


# ---------- 住所から位置（東京大学CSIS シンプルジオコーディング実験） ----------
GEO_URL = 'https://geocode.csis.u-tokyo.ac.jp/cgi-bin/simple_geocode.cgi?charset=UTF8&addr='
LEVEL = {1: '都道府県', 2: '郡など', 3: '市区町村', 4: '政令市の区', 5: '町名・大字', 6: '丁目', 7: '番地', 8: '号'}
PREF = '北海道|東京都|大阪府|京都府|神奈川県|和歌山県|鹿児島県|[一-龥]{2}県'


def clean_addr(x):
    """住所の書き方をそろえる（全角の数字、いろいろな横棒、郵便番号、空白）"""
    if pd.isna(x):
        return ''
    t = unicodedata.normalize('NFKC', str(x))
    t = re.sub(r'〒?\s*(?<!\d)\d{3}-\d{4}(?!\d)', ' ', t, count=1) if re.match(r'\s*〒?\s*\d{3}-\d{4}(?!\d)', t) else t
    t = re.sub(r'(?<=\d)\s*[-‐‑‒–—―−ーｰ]\s*(?=\d)', '-', t)
    return re.sub(r'\s+', ' ', t).strip()


def ask_geo(addr):
    """住所を1件調べる → 結果の辞書。通信に失敗したときはエラーを出す"""
    q = urllib.request.Request(GEO_URL + quote(addr), headers={'User-Agent': 'streamlit-gis-app'})
    with urllib.request.urlopen(q, timeout=15) as f:
        x = ET.fromstring(f.read())
    if x.tag != 'results':
        raise ValueError('住所検索の答えの形が変わっています')
    c = []
    for e in x.iter('candidate'):
        la, lo, lv = (float(e.findtext(k) or 'nan') for k in ('latitude', 'longitude', 'iLvl'))
        if JP[0] < la < JP[1] and JP[2] < lo < JP[3]:
            c.append(((e.findtext('address') or '').replace('/', ''), la, lo, int(lv)))
    return {'conf': int(x.findtext('iConf') or 0), 'read': x.findtext('converted') or '', 'c': c}


# ---------- 住所から位置（ダウンロードした住所データを使う。住所は外に送らない） ----------
ISJ = 'https://nlftp.mlit.go.jp/isj/'
KN = {c: i for i, c in enumerate('〇一二三四五六七八九')}
SAME = str.maketrans('ヶヵがガノのッ龍澤條檜齋齊嶋濱邊壽櫻國廣眞瀧鐵舘藪穗惠曾餠壺諫龜鹽圓萬', 'ケケケケ之之ツ竜沢条桧斎斎島浜辺寿桜国広真滝鉄館薮穂恵曽餅壷諌亀塩円万')   # 書き方がゆれる字を、片方にそろえる


def kan(m):
    """漢数字（九十九まで） → 数字"""
    t = m.group(0)
    if '十' not in t:
        return ''.join(str(KN[c]) for c in t)
    a, b = t.split('十', 1)
    return str((KN.get(a, 0) if a else 1) * 10 + (KN.get(b, 0) if b else 0))


def addr_key(t):
    """住所の書き方のちがいをなくした、照合用の文字。「阿佐谷南一丁目１５番」「阿佐谷南1-15」は同じになる。最後の「-」は残す"""
    t = unicodedata.normalize('NFKC', t)
    t = re.sub(r'(?<![〇一二三四五六七八九十])(?:[一二三四五六七八九]?十[一二三四五六七八九]?|[〇一二三四五六七八九]+)(?=丁目|条|線|番|号)', kan, t)
    t = re.sub(r'(?<=\d)\s*[-‐‑‒–—―−ーｰ]\s*(?=\d)', '-', t)
    t = re.sub(r'(?<=\d)(?:丁目|番地の|番地|番(?!町)|号(?!線)|の(?=\d)|ノ(?=\d))', '-', t)
    t = re.sub(r'(?<=\d)[\s,、].*$', '', t)   # 番地の後の建物名は使わない
    t = re.sub(r'大字|(?<=[村町区市])字', '', re.sub(r'\s', '', t)).translate(SAME)
    return re.sub('-+', '-', re.sub('(?<=[一-龥])ケ(?=[一-龥])', '', t))   # 市ヶ谷 と 市谷、霞ヶ関 と 霞が関 を同じにする


def read_isj(files):
    """位置参照情報（街区レベル・大字町丁目レベル）と、同じ形の住所データを読み、照合の表を作る"""
    town, block = [], []
    for name, raw in files:
        if name.lower().endswith('.zip'):
            with zipfile.ZipFile(io.BytesIO(raw)) as z:
                part = [(n, z.read(n)) for n in z.namelist() if n.lower().endswith('.csv') and not n.startswith('__MACOSX')]
        else:
            part = [(name, raw)]
        for n, b in part:
            for enc in ('utf-8-sig', 'cp932'):
                try:
                    head = [str(c).strip() for c in pd.read_csv(io.BytesIO(b), encoding=enc, nrows=0).columns]
                    break
                except UnicodeDecodeError:
                    head = []
            h = [unicodedata.normalize('NFKC', c).replace('・', '') for c in head]
            want = {'p': '都道府県名', 'c': '市区町村名', 't': '大字町丁目名|大字丁目名|大字町丁目', 'k': '小字通称名', 'n': '街区符号地番', 'y': '緯度', 'x': '経度', 'd': '代表フラグ', 'f1': '更新前履歴フラグ', 'f2': '更新後履歴フラグ'}
            at = {k: next((i for i, c in enumerate(h) if re.fullmatch(w, c)), None) for k, w in want.items()}
            if any(at[k] is None for k in 'pctyx'):
                continue
            at = {k: i for k, i in at.items() if i is not None}
            d = pd.read_csv(io.BytesIO(b), encoding=enc, header=0, names=[f'c{i}' for i in range(len(h))], usecols=[f'c{i}' for i in at.values()], dtype=str, keep_default_na=False).rename(columns={f'c{i}': k for k, i in at.items()})
            for f in ('f1', 'f2'):
                if f in d:
                    d = d[d[f] != '3']   # 3 は、なくなった住所
            d['y'], d['x'] = pd.to_numeric(d['y'], errors='coerce'), pd.to_numeric(d['x'], errors='coerce')
            d = d[d['y'].between(*JP[:2]) & d['x'].between(*JP[2:])]
            if 'k' not in d:
                d['k'] = ''
            if 'd' in d:
                d = d.sort_values('d', ascending=False, kind='stable')   # 代表の点を先に
            (block if 'n' in d else town).append(d[['p', 'c', 't', 'k', 'y', 'x'] + (['n'] if 'n' in d else [])])
    if not town and not block:
        raise ValueError('住所データとして読めませんでした。都道府県名・市区町村名・大字町丁目名・緯度・経度の列が必要です')
    keys, lat, lon, lev, name = [], [], [], [], []

    def put(d, kind):
        g = d['p'] + d['c'] + '\t' + d['t'] + d['k']
        m = {v: addr_key(v.split('\t')[0]) + re.sub('^字', '', addr_key(v.split('\t')[1])) for v in g.unique()}
        k, full = g.map(m), g.str.replace('\t', '')
        if kind == 'n':
            q = {v: addr_key(v) for v in d['n'].unique()}
            k, full, lv = k + d['n'].map(q), full + d['n'], np.full(len(d), 7)
        else:
            lv = np.where(d['t'].str.contains('丁目'), 6, 5)
        keys.append(k.str.rstrip('-'))
        lat.append(d['y']); lon.append(d['x']); lev.append(pd.Series(lv)); name.append(full)
    for d in town:
        put(d, 't')
    for d in block:
        put(d, 'n')
        put(d.groupby(['p', 'c', 't', 'k'], as_index=False)[['y', 'x']].mean(), 't')   # 番地が見つからないときのための、町の真ん中
    a = pd.concat([d[['p', 'c', 'y', 'x']] for d in town + block])
    city = a.groupby(['p', 'c'], as_index=False)[['y', 'x']].mean()
    ck = [addr_key(v) for v in city['p'] + city['c']]
    keys.append(pd.Series(ck)); lat.append(city['y']); lon.append(city['x']); lev.append(pd.Series(np.full(len(city), 3))); name.append(city['p'] + city['c'])
    D = pd.DataFrame({'k': np.concatenate(keys), 'y': np.concatenate(lat), 'x': np.concatenate(lon), 'l': np.concatenate(lev), 'n': np.concatenate(name)}).drop_duplicates('k')
    alias = {}   # 市区町村の書き方のちがい（郡を省く、政令市の市を省く） → 都道府県からの正式な形
    for p, c, k in zip(city['p'], city['c'], ck):
        q = addr_key(c)
        for v in {q, re.sub(r'^[^市]+?郡(?=.+[町村]$)', '', q), re.sub(r'^.+?市(?=.+区$)', '', q)}:
            alias.setdefault(v, []).append((addr_key(p), k))
    return {'at': dict(zip(D['k'], range(len(D)))), 'y': D['y'].to_numpy(), 'x': D['x'].to_numpy(), 'l': D['l'].to_numpy(int), 'n': D['n'].tolist(), 'alias': alias, 'pref': sorted(city['p'].unique(), key=lambda v: a['p'].eq(v).to_numpy().argmax()),
            'town': sum(map(len, town)), 'block': sum(map(len, block)), 'plen': max(map(len, alias))}


def find_isj(db, addr):
    """住所を、頭からできるだけ長く一致するところまで照合する → ask_geo と同じ形の結果"""
    t = addr_key(addr)
    m = re.match(PREF, t)
    pref, rest = (m.group(0), t[m.end():]) if m else ('', t)
    if pref and pref not in {addr_key(p) for p in db['pref']}:
        return {'conf': 0, 'read': '', 'c': [], 'why': 'データに無い県'}
    hit = {}
    for n in range(min(len(rest), db['plen']), 1, -1):
        for p, full in db['alias'].get(rest[:n], []):
            if pref in ('', p) and full not in hit:
                q = full + rest[n:]
                for e in range(len(q), len(full) - 1, -1):
                    if e < len(q) and q[e - 1].isdigit() and q[e].isdigit():
                        continue   # 「15」を「1」と読まない
                    i = db['at'].get(q[:e].rstrip('-'))
                    if i is not None:
                        hit[full] = (db['l'][i], e, i, q[e:])
                        break
    if not hit:
        return {'conf': 0, 'read': '', 'c': []}
    top = max(v[0] for v in hit.values())
    best = [v for v in hit.values() if v[0] == top]
    # 町名の後に、数字ではない文字が続くときは、ちがう町（高井戸 と 高井戸東 など）かもしれない
    odd = all(top in (5, 6) and v[3] and not re.match(r'[-\d]', v[3]) and not (top == 6) for v in best)
    return {'conf': 4 if len(best) > 1 else 5, 'read': '', 'odd': odd, 'c': [(db['n'][v[2]], float(db['y'][v[2]]), float(db['x'][v[2]]), int(v[0])) for v in best]}


def judge(r, low):
    """結果 → 判定の言葉"""
    if r is None:
        return 'まだ'
    if not r['c']:
        return r.get('why', '見つからない')
    if r.get('odd') and not S.get('geo_odd'):
        return '町名を確認'
    if len({c[0] for c in r['c']}) > 1 or r['conf'] == 4:
        return '候補が複数'
    return 'OK' if r['c'][0][3] >= low else '大まかすぎる'


def geo_terms(key):
    st.caption('[CSISシンプルジオコーディング実験](https://geocode.csis.u-tokyo.ac.jp/)を利用（東京大学 空間情報科学研究センター）')
    return st.checkbox('住所をこのサービスに送ることと、[参加規約](https://geocode.csis.u-tokyo.ac.jp/home/simple-geocoding/simple-geocoding-tems-of-use/)に同意する', key=key)


def geo_run(todo):
    """まだ調べていない住所を順に調べて S.geo にためる。途中で止めても、調べた分は残る"""
    bar, miss, err = st.progress(0., '調べています…'), 0, ''
    for n, a in enumerate(todo, 1):
        try:
            S.geo[a] = ask_geo(a)
            miss = 0
        except Exception as e:
            miss, err = miss + 1, str(e)
            if miss >= 3:   # 続けて失敗するときは、相手が混んでいるか通信が切れているので止める
                break
        bar.progress(n / len(todo), f'{n:,} / {len(todo):,}件　{a[:30]}')
        time.sleep(GEO_WAIT * (4 if miss else 1))
    bar.empty()
    left = sum(a not in S.geo for a in todo)
    if left:
        st.error(f'{left:,}件は通信できず、調べられませんでした（{err}）。少し時間をおいて、もう一度押すと続きから調べます。')
    return not left


def isj_data():
    """住所データを選ぶ → 照合の表"""
    if st.checkbox('サンプルの住所データを使う', value=S.name.startswith('サンプル'), key='isj:s'):
        fs, i = None, 'sample'
    else:
        with st.expander('住所データのダウンロード方法（無料）', expanded=not S.get('isj')):
            st.markdown(f'''1. [位置参照情報ダウンロードサービス]({ISJ})（国土交通省）を開く
2. 使う都道府県の「街区レベル」をダウンロードする（番地まで分かる）
3. 「大字・町丁目レベル」もダウンロードする（街区レベルに無い地域を補う）
4. zipのまま、下で選ぶ

1つの県につき2つのファイルです。街区レベルは大きいので、必要な県だけにします。''')
        fs = st.file_uploader('住所データ（zip・CSV、いくつでも）', type=['zip', 'csv'], accept_multiple_files=True, key='isj:up')
        if not fs:
            return S.get('isj') if S.get('isj_id') not in (None, 'sample') else None   # 前に読んだものがあれば、それを使う
        i = tuple(f.file_id for f in fs)
    if S.get('isj_id') != i:
        with st.spinner('住所データを読んでいます…'):
            try:
                S.isj = read_isj([(f.name, f.getvalue()) for f in fs] if fs else [('s.csv', sample_isj())])
            except Exception as e:
                st.error(f'読み込めませんでした: {e}')
                return None
        S.isj_id, S.geo_l = i, {}
    return S.isj


def page_geo(df, la, lo):
    way = st.radio('調べ方', ['ダウンロードした住所データ（住所を検索サービスに送らない）', 'インターネットで調べる（東京大学のサービス）'], key='geo:way')
    db, net = None, way.startswith('イン')
    if not net:
        db = isj_data()
        if db is None:
            return
        st.caption(f'住所データ: {"・".join(db["pref"][:8])}{" など" if len(db["pref"]) > 8 else ""}（番地 {db["block"]:,}件、町名 {db["town"]:,}件）　出典: 国土交通省 位置参照情報')
        st.checkbox('町名の続きが合わない住所も使う', key='geo_odd', help='地方の、大字の後に小字が付く住所などで「町名を確認」が多いときにONにします。町の中心の位置になります')
    else:
        S.geo_odd = False
    S.setdefault('geo_w', {})
    S.setdefault('geo_l', {})
    S.geo = S.geo_w if net else S.geo_l   # 結果は、調べ方ごとに分けて覚える
    S.setdefault('geo_fix', {})
    a, b = st.tabs(['表の住所をまとめて', '1件だけ調べる'])
    with b:
        q = clean_addr(st.text_input('住所', placeholder='例: 東京都杉並区阿佐谷南1-15-1'))
        if st.button('調べる', disabled=net and not geo_terms('geo:ok1') or not q):
            if not net:
                S.geo[q] = find_isj(db, q)
            if q in S.geo or geo_run([q]):
                S.geo_one = q
        r = S.geo.get(S.get('geo_one'))
        if r and not r['c']:
            st.warning('見つかりませんでした。都道府県から入れると、見つかりやすくなります。')
        elif r:
            t = pd.DataFrame([(c[0], c[1], c[2], LEVEL.get(c[3], '不明')) for c in r['c']], columns=['見つかった住所', '緯度', '経度', 'くわしさ'])
            if len(t) > 1:
                st.warning(f'候補が{len(t)}件あります。都道府県から入れると、1つにしぼれます。')
            show(t, hide_index=True, column_config={c: st.column_config.NumberColumn(format='%.6f') for c in ('緯度', '経度')})
            y, x = t['緯度'].to_numpy(), t['経度'].to_numpy()
            draw([points(y, x, [[200, 60, 50]], t['見つかった住所'], 9)], y, x, 380)
    with a:
        text = [c for c in df if not pt.is_numeric_dtype(df[c]) and not pt.is_bool_dtype(df[c]) and not pt.is_datetime64_any_dtype(df[c])]
        need(text, '文字の列がないので、住所を選べません')
        # 住所・所在地の列があればそれを、無ければ 都道府県・市区町村 などに分かれた列を、つなげて使う
        one = [c for c in text if re.search(r'住所|所在地|address', str(c), re.I) and not re.search(r'メール|mail|緯度|経度|見つかった|くわしさ', str(c), re.I)][:1]
        part = [c for k in ('都道府県', '市区町村|市町村', '町名|町域|大字', '丁目|番地') for c in text if re.search(k, str(c))][:4]
        cols = st.multiselect('住所の列（複数選ぶと、選んだ順につなげます）', text, default=one or part, key=f'geo:c{S.get("load_no", 0)}')
        need(cols, '住所の列を選んでください')
        pre = st.text_input('頭に付ける言葉（任意）', placeholder='例: 東京都', help='表の住所に都道府県が無いときに入れます。すでに都道府県がある行には付けません')
        base = df[cols].map(clean_addr).agg(''.join, axis=1)
        has = base.str.match(PREF)
        if pre.strip():
            base = base.where(has | (base == ''), clean_addr(pre) + base)
        addr = base.map(lambda x: S.geo_fix.get(x, x))
        u = [x for x in addr.unique() if x]
        if not net:
            for x in u:   # 手元のデータなので、ボタンを押さなくてもすぐ調べる
                if x not in S.geo:
                    S.geo[x] = find_isj(db, x)
        todo = [x for x in u if x not in S.geo]
        n0 = int((~has & (base != '')).sum())
        metrics([('住所のある行', f'{int((base != "").sum()):,}'), ('ちがう住所', f'{len(u):,}')] + ([('まだ調べていない', f'{len(todo):,}')] if net else []))
        if n0 and not pre.strip():
            st.warning(f'都道府県の無い住所が{n0:,}件あります。ちがう県の同じ地名とまちがえやすいので、分かるときは「頭に付ける言葉」を入れてください。')
        ok = not net or geo_terms('geo:ok')
        if todo:
            k = min(len(todo), GEO_MAX)
            sec = k * (GEO_WAIT + .3)
            st.caption(f'{k:,}件で、およそ{sec / 60:.0f}分かかります。' if sec >= 90 else f'{k:,}件で、およそ{max(sec, 1):.0f}秒かかります。')
            if st.button(f'{k:,}件の位置を調べる' + ('（残りは続けて押す）' if len(todo) > k else ''), type='primary', disabled=not ok):
                if geo_run(todo[:k]):
                    st.rerun()
        if not any(x in S.geo for x in u):
            return
        st.divider()
        low = st.selectbox('どこまで分かれば使うか', [3, 5, 6, 7, 8], index=1, format_func=lambda i: f'{LEVEL[i]}まで' + ('（以上）' if i < 8 else ''), help='細かいほど正確ですが、使える行は減ります')
        R0 = {x: S.geo.get(x) for x in u}
        J = {x: judge(v, low) for x, v in R0.items()}
        row = addr.map(J).fillna('住所が空')
        cnt = row.value_counts()
        metrics([(k, f'{cnt[k]:,}') for k in ('OK', '候補が複数', '町名を確認', '大まかすぎる', '見つからない', 'データに無い県', '住所が空', 'まだ') if k in cnt])
        good = row == 'OK'
        g = lambda i: addr.where(good).map(lambda x: R0[x]['c'][0][i] if isinstance(x, str) and x in R0 else None)
        ny, nx = ('緯度', '経度') if '緯度' not in df and '経度' not in df else ('住所_緯度', '住所_経度')
        new = pd.DataFrame({ny: g(1).astype(float), nx: g(2).astype(float), '見つかった住所': g(0), '住所のくわしさ': g(3).map(LEVEL)}, index=df.index)
        if good.any():
            y, x = new[ny].to_numpy(), new[nx].to_numpy()
            draw([points(y, x, [PAL[0]], tips(pd.DataFrame({'元': addr, '見つかった': new['見つかった住所'].fillna('')}), ['元', '見つかった']))], y, x, 380)
        show(pd.DataFrame({'判定': row, '元の住所': base}).join(new).head(1000), hide_index=True, column_config={c: st.column_config.NumberColumn(format='%.6f') for c in (ny, nx)})
        bad = pd.DataFrame([(x, addr[i], J[addr[i]], ' / '.join(dict.fromkeys(c[0] for c in R0[addr[i]]['c'][:5]))) for i, x in base.drop_duplicates().items() if x and J[addr[i]] not in ('OK', 'まだ')], columns=['元の住所', '直した住所', '判定', '候補'])
        if len(bad):
            with st.expander(f'使えなかった住所を直す（{len(bad):,}件）', expanded=True):
                with st.form('geo:fix', border=False):
                    st.caption('正しい住所に書きかえて、下のボタンを押します。元の表の住所は変わりません。' + ('まず20件を出しています。直すと次が出ます。' if len(bad) > 20 else ''))
                    new_a = {}
                    for p, q, j, c in bad.head(20).itertuples(index=False, name=None):
                        new_a[p] = clean_addr(st.text_input(f'{p}（{j}）', q, key=f'geo:t:{p}:{q}'))
                        if j in ('候補が複数', '町名を確認'):
                            st.caption('候補: ' + c)
                    if st.form_submit_button('直した住所で調べる', disabled=not ok):
                        S.geo_fix = {**S.geo_fix, **{p: q for p, q in new_a.items() if q}}
                        if not net or geo_run([q for q in dict.fromkeys(new_a.values()) if q and q not in S.geo]):
                            st.rerun()
        if good.any():
            st.caption(f'「OK」の{int(good.sum()):,}行に緯度・経度が入り、ほかの行は空のままになります。')
            if st.button('今の表に緯度・経度を付ける', type='primary'):
                set_df(df.drop(columns=[c for c in new if c in df]).join(new), '住所から位置')
                S.pos, S.load_no = (ny, nx), S.get('load_no', 0) + 1
                S.msg = f'{int(good.sum()):,}行に緯度・経度を付けました。ほかの処理は、この位置を使います。'
                st.rerun()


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


# ---------- 人口と店（e-Stat のメッシュ統計と重ねる） ----------
def read_stats(files):
    """e-Stat のメッシュ統計を何個でも読んで、縦につなぐ → 表・メッシュコードの列・桁数"""
    T = []
    for name, raw in files:
        part = [(name, raw)]
        if name.lower().endswith('.zip'):
            with zipfile.ZipFile(io.BytesIO(raw)) as z:
                part = [(n, z.read(n)) for n in z.namelist() if n.lower().endswith(('.txt', '.csv')) and not n.startswith('__MACOSX')]
        for n, b in part:
            d = estat(read_table(b, n))
            d.columns = [str(c).strip() for c in d.columns]
            code = next((c for c in d if mesh_level(d[c])), None)
            if code is not None:
                T.append((mesh_level(d[code]), d.rename(columns={code: 'メッシュコード'})))
    if not T:
        raise ValueError('メッシュコードの列がある統計が見つかりません。e-Stat の「メッシュ」の統計データ（境界データではない方）を選んでください')
    if len({n for n, _ in T}) > 1:
        raise ValueError('メッシュの大きさがちがうファイルが混ざっています。1km・500m・250m のどれかにそろえてください')
    same = {}   # 同じ統計のファイルは縦に、ちがう統計（人口と事業所など）は横につなぐ
    for n, d in T:
        same.setdefault(tuple(d.columns), []).append(d)
    out = None
    for v in same.values():
        d = pd.concat(v, ignore_index=True)
        d['メッシュコード'] = clean_code(d['メッシュコード']).astype(object)
        d = d.drop(columns=[c for c in ('HTKSYORI', 'HTKSAKI', 'GASSAN') if c in d]).drop_duplicates('メッシュコード')
        out = d if out is None else out.merge(d, on='メッシュコード', how='outer', suffixes=('', '（2つ目）'))
    return out, T[0][0]


def sample_stats():
    # 店のサンプルと同じ場所の、架空の人口（500mメッシュ）
    i0, j0 = mesh_index(35.60, 139.58, 9)
    i1, j1 = mesh_index(35.78, 139.83, 9)
    i, j = [v.ravel() for v in np.meshgrid(np.arange(i0, i1), np.arange(j0, j1), indexing='ij')]
    la, lo = index_center(i, j, 9)
    r = np.random.default_rng(5)
    p = (r.gamma(6, 550, len(i)) * (1 - .75 * np.exp(-((la - 35.683) ** 2 + (lo - 139.76) ** 2) / .0006))).round()   # 都心は住む人が少ない
    old = (p * r.normal(.22, .04, len(i)).clip(.08, .4)).round()
    return pd.DataFrame({'メッシュコード': index_to_code(i, j, 9), '人口（総数）': p, '６５歳以上人口　総数': old, '世帯総数': (p / 1.9).round()}), 9


def around(i, j, v):
    """自分と周り8つのメッシュの合計"""
    D = dict(zip(zip(i, j), v))
    return np.array([sum(D.get((p + a, q + b), 0) for a in (-1, 0, 1) for b in (-1, 0, 1)) for p, q in zip(i, j)], float)


def page_pop(df, la, lo):
    st.caption('今の表の店を数えて、e-Stat のメッシュ統計（人口など）と重ねます。人が多いのに店が少ない場所を探せます。')
    t, level = pop_source(la, lo, 'pop')
    num = [c for c in t if c != 'メッシュコード' and pt.is_numeric_dtype(t[c])]
    need(num, '数値の列がありません')
    v = pick('重ねる統計', num, ['人口（総数）', '人口(総数)', '人口総数', '総数'], key='pop:v:' + '|'.join(num)[:200])
    kind = next((c for c in ('種類', '業種', '分類') if c in df), None)
    ok = np.isfinite(la) & np.isfinite(lo)
    if kind:
        vals = values_of(df[kind])   # 駅・バス停は店ではないので、初めから外しておく
        use = st.multiselect(f'数える店（{kind}、空なら全部）', vals, default=[k for k in vals if k not in ('駅', 'バス停')] if {'駅', 'バス停'} & set(vals) else [], key=f'pop:k{S.get("load_no", 0)}')
        if use:
            ok &= df[kind].astype('string').str.strip().isin(use).fillna(False).to_numpy(bool)
    need(ok.any(), '数える店がありません')
    wide = st.radio('数え方', ['周りの8メッシュも含める（おすすめ）', 'そのメッシュの中だけ'], horizontal=True, help='となりのメッシュの店にも歩いて行けるので、ふつうは周りも含めます').startswith('周り')
    # 店を統計と同じ大きさのメッシュで数える
    si, sj = mesh_index(la[ok], lo[ok], level)
    n = pd.DataFrame({'_i': si, '_j': sj}).value_counts().rename('店の数').reset_index()
    i, j = code_to_index(t['メッシュコード'].tolist(), level)
    P = pd.DataFrame({'_i': i, '_j': j, 'メッシュコード': t['メッシュコード'], v: t[v]})[i >= 0]
    m = P.merge(n, on=['_i', '_j'], how='outer')
    lost = int(m.loc[m['メッシュコード'].isna(), '店の数'].sum())
    m['メッシュコード'] = m['メッシュコード'].where(m['メッシュコード'].notna(), index_to_code(m['_i'], m['_j'], level))
    m['店の数'] = m['店の数'].fillna(0).astype(int)
    have = m[v].notna()
    need((have & (m['店の数'] > 0)).any(), '店と統計の場所が重なっていません。統計のファイルが、店のある地域のものか確かめてください')
    # 店のデータが無い地域を「店が0」とまちがえないように、店が散らばっている範囲（外側の店を結んだ形）だけで比べる
    y, x = index_center(m['_i'], m['_j'], level)
    inside = np.ones(len(m), bool)
    A = np.isfinite(la) & np.isfinite(lo)   # 種類をしぼっても範囲が変わらないように、全部の店で決める
    if st.checkbox('店のデータがある範囲だけで比べる', value=True, help='外側の店を結んだ範囲の中だけを使います。外すと、店を集めていない地域も「店が0」として出ます'):
        import shapely
        hull = shapely.convex_hull(shapely.multipoints(np.c_[lo[A], la[A]])).buffer(1e-6)
        inside = shapely.contains_xy(hull, x, y) | (m['店の数'] > 0).to_numpy()
    V, N = v, '店の数'
    if wide:
        V, N = f'周辺9メッシュの{v}', '周辺9メッシュの店の数'
        m[V], m[N] = around(m['_i'], m['_j'], m[v].fillna(0) * inside), around(m['_i'], m['_j'], m['店の数']).astype(int)
    m[f'1店あたりの{v}'] = (m[V] / m[N].where(m[N] > 0)).round(1)
    # 率: 人口に対する店の数。種類ごとにも出す
    a, b = st.columns(2)
    unit = a.selectbox('率の単位', [10000, 1000, 1], format_func=lambda u: {10000: '1万人あたりの店の数', 1000: '1,000人あたりの店の数', 1: '1人あたりの店の数'}[u], key='pop:u')
    low = b.number_input('人口がこれより少ない所は、率を出さない', 0, 100000, 300, step=100, key='pop:l', help='人が少ない所は、店が1つあるだけで率がとても大きくなり、比べられないためです')
    uw = {10000: '1万人', 1000: '千人', 1: '1人'}[unit]
    base9 = m[V].where(m[V] >= max(low, 1))
    dig = {10000: 2, 1000: 3, 1: 6}[unit]
    rate = {f'店の率（{uw}あたり）': m[N]}
    if kind:
        ks = df[kind].astype('string').str.strip()
        for k in (use or ks[ok].value_counts().index[:8].tolist()):
            w = (ok & (ks == k).fillna(False).to_numpy(bool))
            i2, j2 = mesh_index(la[w], lo[w], level)
            cnt_k = pd.Series(1, index=pd.MultiIndex.from_arrays([i2, j2])).groupby(level=[0, 1]).sum().to_dict()
            z = np.array([cnt_k.get(p, 0) for p in zip(m['_i'], m['_j'])], float)
            rate[f'{k}率（{uw}あたり）'] = around(m['_i'], m['_j'], z) if wide else z
    for k, z in rate.items():
        m[k] = (np.asarray(z, float) / base9 * unit).round(dig)
    q = m[inside & have.to_numpy()].reset_index(drop=True)
    need(len(q), '比べられるメッシュがありません。「店のデータがある範囲だけで比べる」を外してみてください')
    tot, cnt = q[v].sum(), int(q['店の数'].sum())
    metrics([('比べたメッシュ', f'{len(q):,}'), ('店の数', f'{cnt:,}'), (f'{v}の合計', f'{tot:,.0f}'), (f'1店あたりの{v}', f'{tot / cnt:,.0f}' if cnt else '-')])
    if lost:
        st.caption(f'店{lost:,}件は、統計の無いメッシュ（人が住んでいない場所や、ファイルの範囲外）にあるので、入っていません。')
    cy, cx = index_center(q['_i'], q['_j'], level)
    q['中心の緯度'], q['中心の経度'] = np.round(cy, 6), np.round(cx, 6)
    val = st.radio('地図に出す値', list(dict.fromkeys([f'1店あたりの{v}', *rate, v, V, '店の数', N])), horizontal=True, key='pop:val' + str(list(rate)))
    col, leg = colors_for(q[val])
    leg = [(c, ('人口が少ない' if val in rate else '店が0') if b == '欠損' else b) for c, b in leg]
    out = q.drop(columns=['_i', '_j'])
    lay = [mesh_layer(q['_i'], q['_j'], level, col, tips(out.fillna('-'), [c for c in out if not c.startswith('中心') and (c not in rate or c == val)]))]
    if st.checkbox('店の点も重ねる', key='pop:p'):
        lay.append(points(la[ok], lo[ok], [[200, 60, 50]], [str(z) for z in df.loc[ok, pick_name(df)]], 3))
    draw(lay, cy, cx)
    legend(leg, val)
    # 種類ごとの、範囲全体の率
    if kind and tot:
        k0 = ks[ok].value_counts()
        k0 = k0[[k for k in k0.index if f'{k}率（{uw}あたり）' in rate]]
        in_q = set(zip(q['_i'], q['_j']))
        rows = []
        for k in k0.index:
            w = (ok & (ks == k).fillna(False).to_numpy(bool))
            c_ = sum(p in in_q for p in zip(*mesh_index(la[w], lo[w], level)))
            z = q[f'{k}率（{uw}あたり）']
            rows.append((k, c_, round(c_ / tot * unit, dig), z.median(), z.max(), f'{(z == 0).sum() / max(z.notna().sum(), 1):.0%}'))
        st.write('**種類ごとの率**')
        show(pd.DataFrame(rows, columns=['種類', '店の数', f'全体の率（{uw}あたり）', 'メッシュの真ん中の値', 'メッシュの最大', '率が0のメッシュ']), hide_index=True)
    st.write('**人が多いのに店が少ない場所**')
    st.caption(f'{V}が真ん中より多いメッシュを、店が0の所、1店あたりが多い所の順に並べています。')
    rank = out[out[V] >= out[V].median()].assign(_k=lambda d: d[f'1店あたりの{v}'].fillna(np.inf)).sort_values(['_k', V], ascending=False).drop(columns='_k')
    show(rank.head(100), hide_index=True)
    st.caption('OpenStreetMap は、みんなで書き込む地図です。店が少ないのは、まだ登録されていないだけのことがあります。候補は、ほかの地図でも確かめてください。また、店を集めた範囲の端は、となりの市区町村の店が入らないので、少なめに見えます。となりの市区町村もいっしょにダウンロードすると正確です。')
    download(out, f'population_shop_{level}.csv', '全部のメッシュをCSVで保存')
    st.divider()
    st.write('**今の表の各店にも、その場所の人口を付けられます**')
    ai, aj = mesh_index(np.where(A, la, 0), np.where(A, lo, 100), level)
    g = pd.DataFrame({'_i': ai, '_j': aj}).merge(m[['_i', '_j', 'メッシュコード', v]].assign(z=around(m['_i'], m['_j'], m[v].fillna(0))), on=['_i', '_j'], how='left')
    new = pd.DataFrame({'メッシュコード': g['メッシュコード'], f'メッシュの{v}': g[v], f'周辺9メッシュの{v}': g['z']}).mask(np.repeat(~A[:, None], 3, axis=1))
    add_cols(df, new.set_axis(df.index), '人口と店')


def pick_name(df):
    return next((c for c in df if re.search('店名|名前|名$|name|ID', str(c))), df.columns[0])


# ---------- 人の流れ ----------
def spread(sy, sx, amount, cy, cx, pull, walk):
    """人を、近い所ほど・引きつける力が強い所ほど多く来るように分ける（ハフモデルと同じ考え方）→ (どこから, どこへ, 人数)"""
    T = tree(cy, cx)
    q = np.radians(np.c_[sy, sx])
    hit, far = T.query_radius(q, walk * 4 / R, return_distance=True)
    d1, i1 = T.query(q, k=1)
    A, B, W = [], [], []
    for k, (h, f) in enumerate(zip(hit, far)):
        if not len(h):
            h, f = i1[k], d1[k]
        w = pull[h] * np.exp(-f * R / walk)
        A.append(np.full(len(h), k)); B.append(h); W.append(amount[k] * w / w.sum())
    return np.concatenate(A), np.concatenate(B), np.concatenate(W)


def read_flow(files):
    """国土交通省「全国の人流オープンデータ」（1kmメッシュの滞在人口）→ 1メッシュ1行の表・期間"""
    P = []

    def walk_zip(name, raw):
        if name.lower().endswith('.zip'):
            with zipfile.ZipFile(io.BytesIO(raw)) as z:
                for n in z.namelist():
                    if n.lower().endswith(('.zip', '.csv')) and not n.startswith('__MACOSX'):
                        walk_zip(n, z.read(n))
        elif b'mesh1kmid' in raw[:200]:
            P.append(pd.read_csv(io.BytesIO(raw), usecols=['mesh1kmid', 'year', 'month', 'dayflag', 'timezone', 'population']))
    for n, b in files:
        walk_zip(n, b)
    if not P:
        raise ValueError('人流オープンデータの「1kmメッシュ別の滞在人口」（monthly_mdp_mesh1km）が見つかりません')
    d = pd.concat(P, ignore_index=True)
    ym = d['year'].astype(int) * 100 + d['month'].astype(int)
    d['k'] = d['dayflag'].map({0: '休日', 1: '平日', 2: '全日'}).astype(str) + 'の' + d['timezone'].map({0: '昼', 1: '深夜', 2: '1日'}).astype(str)
    t = d.pivot_table(index='mesh1kmid', columns='k', values='population', aggfunc='mean').round()
    t = t[[c for c in ('平日の昼', '平日の深夜', '休日の昼', '休日の深夜', '全日の1日') if c in t]].reset_index()
    t.columns.name = None
    t.insert(0, 'メッシュコード', t.pop('mesh1kmid').astype('int64').astype(str))
    f = lambda v: f'{v // 100}年{v % 100}月'
    return t, f(ym.min()) + ('' if ym.min() == ym.max() else f'〜{f(ym.max())}')


def shop_filter(df, ok, label, key, skip=()):
    """種類でしぼる → 使う行・種類の列"""
    kind = next((c for c in ('種類', '業種', '分類') if c in df), None)
    if not kind:
        return ok, None
    vals = values_of(df[kind])
    use = st.multiselect(f'{label}（{kind}、空なら全部）', vals, default=[v for v in vals if v not in skip] if any(v in skip for v in vals) else [], key=f'{key}{S.get("load_no", 0)}')
    return (ok & df[kind].astype('string').str.strip().isin(use).fillna(False).to_numpy(bool) if use else ok), kind


def page_flow(df, la, lo):
    ok = np.isfinite(la) & np.isfinite(lo)
    how = st.radio('調べ方', ['駅と人口から見積もる（500m）', '実測の滞在人口を見る（1km）'], horizontal=True, key='fl:h')
    shop, _ = shop_filter(df, ok, '数える店', 'fl:k', ('駅', 'バス停'))
    if how.startswith('実測'):
        with st.expander('データのダウンロード方法（無料・登録が必要）', expanded='fl_t' not in S):
            st.markdown('''1. [全国の人流オープンデータ](https://www.geospatial.jp/ckan/dataset/mlit-1km-fromto)（国土交通省）を開き、無料のユーザー登録をしてログインする
2. 使う都道府県の「monthly_mdp_mesh1km」をダウンロードする
3. zipのまま、下で選ぶ。月ごとのファイルが入っていれば、平均します

携帯電話の位置情報から出した、実際に人がいた数です。期間は2019年1月〜2021年12月で、2020年からは新型コロナの影響が入っています。''')
        fs = st.file_uploader('人流オープンデータ（zip・csv、いくつでも）', type=['zip', 'csv'], accept_multiple_files=True, key='fl:up')
        need(fs, 'ファイルを選んでください')
        k = tuple(f.file_id for f in fs)
        if S.get('fl_id') != k:
            with st.spinner('読み込んでいます…'):
                try:
                    S.fl_t, S.fl_id = read_flow([(f.name, f.getvalue()) for f in fs]), k
                except Exception as e:
                    st.error(f'読み込めませんでした: {e}')
                    st.stop()
        t, when = S.fl_t
        t = t.copy()
        i, j = code_to_index(t['メッシュコード'].tolist(), 8)
        cy, cx = index_center(i, j, 8)
        near = (cy > np.nanmin(la) - .02) & (cy < np.nanmax(la) + .02) & (cx > np.nanmin(lo) - .02) & (cx < np.nanmax(lo) + .02)
        need(near.any(), '今の表の場所に、人流のデータがありません。都道府県を確かめてください')
        t, i, j, cy, cx = t[near].reset_index(drop=True), i[near], j[near], cy[near], cx[near]
        if {'平日の昼', '平日の深夜'} <= set(t):
            t['昼と夜の比（平日）'] = (t['平日の昼'] / t['平日の深夜']).round(2)
        if {'平日の昼', '休日の昼'} <= set(t):
            t['休日と平日の比（昼）'] = (t['休日の昼'] / t['平日の昼']).round(2)
        si, sj = mesh_index(la[shop], lo[shop], 8)
        n = pd.Series(1, index=pd.MultiIndex.from_arrays([si, sj])).groupby(level=[0, 1]).sum().to_dict()
        t['店の数'] = [n.get(p, 0) for p in zip(i, j)]
        main = next((c for c in ('平日の昼', '休日の昼', '全日の1日') if c in t), t.columns[1])
        t[f'1店あたりの人（{main}）'] = (t[main] / t['店の数'].where(t['店の数'] > 0)).round()
        st.caption(f'期間: {when}（1日あたりの平均）　出典: 全国の人流オープンデータ（国土交通省）を加工')
        val = st.radio('地図に出す値', list(t.columns[1:]), horizontal=True, key='fl:v1')
        col, leg = colors_for(t[val])
        draw([mesh_layer(i, j, 8, col, tips(t.fillna('-'), list(t.columns)))], cy, cx)
        legend(leg, val)
        st.caption('昼と夜の比が1より大きい所は、昼に人が集まる街（オフィス・商業）。1より小さい所は、住宅地です。')
        show(t.sort_values(val, ascending=False), hide_index=True)
        download(t, 'people_1km.csv')
        ai, aj = mesh_index(np.where(ok, la, 0), np.where(ok, lo, 100), 8)
        g = pd.DataFrame({'_i': ai, '_j': aj}).merge(t.assign(_i=i, _j=j), on=['_i', '_j'], how='left')
        new = g[[c for c in t if 'の昼' in c or 'の深夜' in c or c.startswith('昼と')]].add_prefix('人流_').where(pd.Series(ok), None)
        add_cols(df, new.set_axis(df.index), '人の流れ')
        return
    st.caption('駅を使う人と、住んでいる人が、近い所ほど多く歩いて行くと考えて、500mごとの1日の人の数を見積もります。')
    t, level = pop_source(la, lo, 'fl')
    num = [c for c in t if c != 'メッシュコード' and pt.is_numeric_dtype(t[c])]
    need(num, '数値の列がありません')
    v = pick('人口の列', num, ['人口（総数）', '人口(総数)', '人口総数', '総数'], key='fl:p:' + '|'.join(num)[:200])
    # 駅
    kc = next((c for c in ('種類', '業種', '分類') if c in df), None)
    rider = [c for c in df if '乗降客数' in str(c) and pt.is_numeric_dtype(df[c])]
    here = kc and rider and (df[kc].astype('string') == '駅').any()
    ways = (['今の表の駅'] if here else []) + (['サンプルの駅（架空）'] if S.name.startswith('サンプル') else []) + ['自動で読み込む', 'ファイルを選ぶ']
    way = st.radio('駅のデータ', ways, horizontal=True, key=f'fl:st{len(ways)}')
    if way.startswith('今'):
        w = ok & (df[kc].astype('string') == '駅').fillna(False).to_numpy(bool)
        e = df[w].reset_index(drop=True)
        ey, ex = la[w], lo[w]
    else:
        if way.startswith('サンプル'):
            e = sample_second()
        elif way.startswith('自動'):
            e = in_box(load_station(), .03)
        else:
            up = st.file_uploader('駅のデータ（駅別乗降客数）', type=TYPES, key='fl:eki')
            need(up, 'ファイルを選んでください')
            try:
                e = read_any(up.getvalue(), up.name)[0]
                e = one_station(e) if '駅名' in e and any(re.fullmatch(r'乗降客数_\d{4}', str(c)) for c in e) else e
            except Exception as x:
                st.error(f'読み込めませんでした: {x}')
                st.stop()
        y0, x0 = guess(e, ['緯度', 'latitude', 'lat', 'y'], 20, 47), guess(e, ['経度', 'longitude', 'lon', 'lng', 'x'], 120, 155)
        need(y0 and x0, '駅のデータに、緯度・経度の列がありません')
        ey, ex = to_deg(e[y0]).to_numpy(float), to_deg(e[x0]).to_numpy(float)
    rc = [c for c in e if pt.is_numeric_dtype(e[c]) and '乗降' in str(c)] or [c for c in e if pt.is_numeric_dtype(e[c]) and c not in ('緯度', '経度')]
    need(rc, '乗降客数の列がありません')
    rv = pick('乗降客数の列', rc[::-1] if way.startswith('ファイル') else rc, key='fl:r:' + '|'.join(map(str, rc))[:200])
    a, b, c = st.columns(3)
    walk = a.select_slider('歩いて行く距離の目安', [200, 300, 400, 500, 700, 1000], 400, format_func=lambda x: f'{x}m', key='fl:w', help='この距離だけ離れるごとに、行く人が約3分の1に減ると考えます')
    out_p = b.number_input('住んでいる人のうち、1日に外に出る割合（%）', 0, 100, 80, step=5, key='fl:o', help='仮の値です。調査の値があれば、変えてください')
    draw_in = c.checkbox('店が多い所ほど、人が集まると考える', value=True, key='fl:a')
    ci, cj = code_to_index(t['メッシュコード'].tolist(), level)
    cy, cx = index_center(ci, cj, level)
    pop = pd.to_numeric(t[v], errors='coerce').fillna(0).to_numpy(float)
    b0, b1, b2, b3 = np.nanmin(la[ok]), np.nanmax(la[ok]), np.nanmin(lo[ok]), np.nanmax(lo[ok])
    p = .02
    w = (ci >= 0) & (cy > b0 - p) & (cy < b1 + p) & (cx > b2 - p) & (cx < b3 + p)
    need(w.any(), '今の表の場所に、人口のデータがありません')
    e_ok = np.isfinite(ey) & np.isfinite(ex) & (ey > b0 - p) & (ey < b1 + p) & (ex > b2 - p) & (ex < b3 + p)
    # 人が住んでいないメッシュ（駅前のオフィス街など）も、行き先に入れる
    si, sj = mesh_index(la[shop], lo[shop], level)
    ei, ej = mesh_index(ey[e_ok], ex[e_ok], level)
    base = {k: q for k, q in zip(zip(ci[w], cj[w]), pop[w])}
    for k in list(zip(si, sj)) + list(zip(ei, ej)):
        base.setdefault(k, 0.)
    I, J = np.array(list(base)).T
    P = np.array(list(base.values()))
    y, x = index_center(I, J, level)
    n = pd.Series(1, index=pd.MultiIndex.from_arrays([si, sj])).groupby(level=[0, 1]).sum().to_dict() if len(si) else {}
    N = np.array([n.get(k, 0) for k in base])
    pull = 1. + (N if draw_in else 0)
    ride = pd.to_numeric(e[rv], errors='coerce').fillna(0).to_numpy(float)[e_ok] / 2   # 乗った人と降りた人の合計なので、半分が人数の目安
    home = np.zeros(len(I))
    u = P > 0
    if u.any():
        _, B, W = spread(y[u], x[u], P[u] * out_p / 100, y, x, pull, walk)
        np.add.at(home, B, W)
    rail = np.zeros(len(I))
    lines = None
    if len(ride) and ride.sum():
        A_, B, W = spread(ey[e_ok], ex[e_ok], ride, y, x, pull, walk)
        np.add.at(rail, B, W)
        lines = pd.DataFrame({'a': A_, 'b': B, 'w': W}).nlargest(150, 'w')
    else:
        st.warning('この範囲に、乗降客数の入った駅がありません。住んでいる人だけで計算します。')
    m = pd.DataFrame({'メッシュコード': index_to_code(I, J, level), '人の流れ（見積もり）': (home + rail).round().astype(int), 'うち駅から': rail.round().astype(int), 'うち住んでいる人': home.round().astype(int), v: P.astype(int), '店の数': N})
    m['1店あたりの人の流れ'] = (m['人の流れ（見積もり）'] / m['店の数'].where(m['店の数'] > 0)).round()
    q = (y > b0 - .003) & (y < b1 + .003) & (x > b2 - .003) & (x < b3 + .003)   # 外側のメッシュは計算にだけ使う
    e_in = (ey[e_ok] > b0 - .003) & (ey[e_ok] < b1 + .003) & (ex[e_ok] > b2 - .003) & (ex[e_ok] < b3 + .003)
    metrics([('範囲の中の駅', f'{int(e_in.sum()):,}'), ('駅を使う人（1日）', f'{ride[e_in].sum():,.0f}'), ('外に出る住民（1日）', f'{(P[q] * out_p / 100).sum():,.0f}')])
    f = m[q].reset_index(drop=True)
    val = st.radio('地図に出す値', ['人の流れ（見積もり）', 'うち駅から', 'うち住んでいる人', '1店あたりの人の流れ'], horizontal=True, key='fl:v2')
    col, leg = colors_for(f[val])
    leg = [(c, '店が0' if k == '欠損' else k) for c, k in leg]
    lay = [mesh_layer(I[q], J[q], level, col, tips(f.fillna('-'), list(f.columns)))]
    if lines is not None:
        if st.checkbox('駅からの流れを線で出す', value=True, key='fl:l'):
            L = pd.DataFrame({'s': np.c_[ex[e_ok], ey[e_ok]][lines['a']].round(6).tolist(), 'e': np.c_[x, y][lines['b']].round(6).tolist(), 'w': 1 + 9 * np.sqrt(lines['w'].to_numpy() / lines['w'].max())})
            lay.append(pdk.Layer('LineLayer', L, get_source_position='s', get_target_position='e', get_width='w', get_color=[217, 130, 43], opacity=.6))
        nm = pick_name(e)
        lay.append(points(ey[e_ok], ex[e_ok], [[200, 60, 50]], [f'{k}: {r_ * 2:,.0f}人（乗降）' for k, r_ in zip(e.loc[e_ok, nm], ride)], 6))
    draw(lay, y[q], x[q])
    legend(leg + ([([200, 60, 50], '駅'), ([217, 130, 43], '駅からの流れ（太いほど多い、上位150本）')] if lines is not None else []), val)
    st.write('**人の流れが多いのに、店が少ない場所**')
    top = f[f['人の流れ（見積もり）'] >= f['人の流れ（見積もり）'].median()].assign(_k=lambda d: d['1店あたりの人の流れ'].fillna(np.inf)).sort_values(['_k', '人の流れ（見積もり）'], ascending=False).drop(columns='_k')
    show(top.head(100), hide_index=True)
    st.caption('**これは見積もりで、実際に数えた人数ではありません。** 場所どうしの多い・少ないを比べるために使ってください。車・バス・自転車で来る人、乗りかえだけの人、時間帯は分けていません。実際の人数は「実測の滞在人口」で確かめられます。')
    download(f, 'flow_estimate.csv')
    ai, aj = mesh_index(np.where(ok, la, 0), np.where(ok, lo, 100), level)
    g = pd.DataFrame({'_i': ai, '_j': aj}).merge(m[['人の流れ（見積もり）', 'うち駅から']].assign(_i=I, _j=J), on=['_i', '_j'], how='left')
    add_cols(df, g[['人の流れ（見積もり）', 'うち駅から']].where(pd.Series(ok)).set_axis(df.index), '人の流れ')


# ---------- 商店街・歩行者道路 ----------
STREET = '商店街|商店会|銀座|仲見世|仲店|アーケード|横丁|横町|モール|中央街|一番街'
STREET_COLOR = {'商店街': [200, 60, 50], '歩行者専用道路': [47, 142, 90], '屋根つきの通り': [217, 130, 43], '商店街らしい通り': [140, 80, 170], 'ふつうの道': [150, 160, 172]}


def street_query(box, all_):
    b = '(' + ','.join(f'{v:.4f}' for v in box) + ')'
    if all_:
        q = f'way["highway"~"^(pedestrian|living_street|residential|unclassified|tertiary|secondary|primary|footway|service)$"]{b};'
    else:
        q = f'way["highway"="pedestrian"]{b};way["highway"]["name"~"{STREET}"]{b};way["highway"]["covered"~"^(yes|arcade)$"]{b};way["highway"]["abutters"="retail"]{b};'
    return f'[out:json][timeout:90];\n({q}way["landuse"="retail"]{b};);\nout geom;'


def street_kind(t):
    name = unicodedata.normalize('NFKC', str(t.get('name:ja') or t.get('name') or ''))
    if t.get('landuse') == 'retail' or t.get('abutters') == 'retail' or re.search(STREET, name):
        return '商店街'
    if t.get('highway') == 'pedestrian':
        return '歩行者専用道路'
    if t.get('covered') in ('yes', 'arcade'):
        return '屋根つきの通り'
    return 'ふつうの道'


def streets(ways, flat):
    """道・区域を、同じ名前でつながっているものごとに1つの通りにまとめる → 表（形はメートルの平面）"""
    import shapely
    P = {}
    for k, (t, c) in enumerate(ways):
        kind = street_kind(t)
        if kind == 'ふつうの道' and t.get('highway') in ('footway', 'service'):
            continue
        xy = flat(c[:, 1], c[:, 0])
        area = len(xy) > 3 and (c[0] == c[-1]).all() and (t.get('landuse') == 'retail' or t.get('area') == 'yes')
        g = shapely.Polygon(xy).buffer(0) if area else shapely.LineString(xy)
        if g.is_empty:
            continue
        name = t.get('name:ja') or t.get('name')
        key = (kind, name) if name else (kind, None) if kind != 'ふつうの道' else (kind, k)
        P.setdefault(key, []).append((g, area, t.get('covered') in ('yes', 'arcade'), t.get('highway') == 'pedestrian'))
    out = []
    for (kind, name), G in P.items():
        # 同じ名前でも離れていれば別の通り（名前があれば150m、無ければ5mまでをつながっているとみなす）
        gap = 75 if isinstance(name, str) else 2.5
        geo = np.array([g[0] for g in G], dtype=object)
        lump = shapely.get_parts(shapely.union_all(shapely.buffer(geo, gap)))
        for q in lump:
            w = shapely.intersects(q, geo)
            line = [g for g, z in zip(G, w) if z]
            m = sum(g[0].length for g in line if not g[1])
            out.append((name if isinstance(name, str) else '（名前なし）', kind, m, any(g[2] for g in line), any(g[3] for g in line), shapely.union_all([g[0] for g in line])))
    return pd.DataFrame(out, columns=['通りの名前', '通りの種類', '長さ(m)', '屋根つき', '歩行者専用', 'g'])


def sample_streets():
    # 店のサンプルの、店が集まっている所に作った、架空の通り
    d = sample_main().dropna(subset=['緯度', '経度'])
    y, x = d['緯度'].to_numpy(float), d['経度'].to_numpy(float)
    left, out = np.ones(len(d), bool), []
    for t in ({'highway': 'pedestrian', 'name': '青葉銀座商店街', 'covered': 'yes'}, {'highway': 'pedestrian', 'name': 'みどり遊歩道'}, {'highway': 'residential', 'name': 'ふつう通り'}):
        D = dist_m(y[:, None], x[:, None], y[None], x[None]) + np.where(left[:, None] & left[None], 0, 1e9)
        k = np.sort(D, axis=1)[:, 9].argmin()   # 10軒が一番近くに集まっている所
        h = np.argsort(D[k])[:10]
        o = h[best_order(D[np.ix_(h, h)], None)]
        out.append((t, np.c_[x[o], y[o]]))
        left[D[k] < 600] = False
    return out


def page_street(df, la, lo):
    st.caption('店が、商店街・歩行者専用道路・屋根つきの通り（アーケード）のどこにあるかを調べます。')
    ok = np.isfinite(la) & np.isfinite(lo)
    shop, kind = shop_filter(df, ok, '数える店', 'sr:k', ('駅', 'バス停'))
    need(shop.any(), '店がありません')
    all_ = False
    if st.checkbox('サンプルの通りを使う（架空）', value=S.name.startswith('サンプル'), key='sr:s'):
        ways, fid = None, 'sample'
    else:
        with st.expander('通りのデータのダウンロード方法（無料）', expanded=True):
            all_ = st.checkbox('ふつうの道も入れて、店の並び方から商店街を探す（ファイルが大きくなります）', key='sr:all', help='OpenStreetMap に商店街として登録されていない通りも、見つけられます')
            y, x = la[shop], lo[shop]
            box = [np.quantile(y, .01) - .003, np.quantile(x, .01) - .003, np.quantile(y, .99) + .003, np.quantile(x, .99) + .003]
            km = float(dist_m(box[0], box[1], box[2], box[3])) / 1000
            if km > (10 if all_ else 40):
                st.warning(f'範囲が約{km:.0f}kmと広いので、失敗するかもしれません。店を1つの市区町村くらいにしぼるのがおすすめです。')
            q = street_query(box, all_)
            st.link_button('通りの検索ページを開く（Overpass turbo）', 'https://overpass-turbo.eu/?Q=' + quote(q, safe=''))
            st.markdown('''1. 開いたページで「実行（Run）」を押す
2. 「エクスポート（Export）」→「GeoJSON」の「ダウンロード（download）」を押す
3. 保存したファイルを、下で選ぶ

データの出典: © OpenStreetMap contributors（[ODbL](https://www.openstreetmap.org/copyright)）''')
            st.code(q, language=None)
        up = st.file_uploader('通りのデータ（GeoJSON）', type=['geojson', 'json', 'zip'], key='sr:up')
        need(up, '通りのデータを選んでください')
        fid = up.file_id
    lat0 = float(np.median(la[shop]))
    flat = lambda a, b: np.c_[np.radians(b) * R * np.cos(np.radians(lat0)), np.radians(a) * R]
    if S.get('sr_id') != (fid, lat0):
        with st.spinner('通りを読んでいます…'):
            try:
                S.sr_t, S.sr_id = streets(sample_streets() if fid == 'sample' else read_ways(up.getvalue(), up.name, True), flat), (fid, lat0)
            except Exception as e:
                st.error(f'読み込めませんでした: {e}')
                st.stop()
    T = S.sr_t.copy()
    need(len(T), '使える通りがありません')
    import shapely
    a, b = st.columns(2)
    reach = a.number_input('通りから何m以内の店を、その通りの店とするか', 5, 100, 25, step=5, key='sr:r', help='店の点は建物の真ん中にあることが多いので、道の幅より少し広くします')
    th = b.number_input('商店街らしいとみなす、100mあたりの店の数', 1., 30., 5., step=1., key='sr:t', help='ふつうの道のうち、店が5軒以上あって、これより店が多い通りを「商店街らしい通り」にします')
    pt_ = shapely.points(flat(la[shop], lo[shop]))
    at = np.flatnonzero(shop)

    def attach(kinds):
        """決めた種類の通りの中で、一番近いものに店を結びつける → 店ごとの通りの番号・距離"""
        idx, dist = np.full(len(at), -1), np.full(len(at), np.nan)
        w = np.flatnonzero(T['通りの種類'].isin(kinds))
        if len(w):
            z = shapely.STRtree(T['g'].to_numpy()[w])
            (p, k), d = z.query_nearest(pt_, max_distance=float(reach), return_distance=True, all_matches=False)
            idx[p], dist[p] = w[k], d
        return idx, dist
    # 商店街などに入る店を先に決め、残りをふつうの道に結びつける
    sp = ['商店街', '歩行者専用道路', '屋根つきの通り']
    idx, dist = attach(sp)
    i2, d2 = attach(['ふつうの道'])
    rest = idx < 0
    idx[rest], dist[rest] = i2[rest], d2[rest]
    cnt = np.bincount(idx[idx >= 0], minlength=len(T))
    T['店の数'] = cnt
    T['100mあたりの店'] = (cnt / T['長さ(m)'].where(T['長さ(m)'] >= 30) * 100).round(1)
    like = (T['通りの種類'] == 'ふつうの道') & (T['店の数'] >= 5) & (T['100mあたりの店'] >= th)
    T.loc[like, '通りの種類'] = '商店街らしい通り'
    if kind:
        kv = df[kind].astype('string').str.strip().to_numpy(object)[at]
        T['多い種類'] = [''] * len(T)
        for k in np.unique(idx[idx >= 0]):
            T.loc[k, '多い種類'] = '、'.join(f'{n}{c}' for n, c in pd.Series(kv[idx == k]).value_counts().head(3).items())
    where = np.where(idx >= 0, T['通りの種類'].to_numpy(object)[idx], 'どの通りからも遠い')
    where = np.where(where == 'ふつうの道', 'そのほか', np.where(where == 'どの通りからも遠い', 'そのほか', where))
    c0 = pd.Series(where).value_counts()
    metrics([('調べた店', f'{len(at):,}')] + [(k, f'{c0[k]:,}（{c0[k] / len(at):.0%}）') for k in list(sp) + ['商店街らしい通り'] if k in c0])
    # 地図
    back = lambda g: [np.c_[np.degrees(p[:, 0] / (R * np.cos(np.radians(lat0)))), np.degrees(p[:, 1] / R)].round(6).tolist() for p in [shapely.get_coordinates(q) for q in shapely.get_parts(shapely.boundary(g) if g.geom_type.endswith('Polygon') else g)]]
    v = T[T['通りの種類'] != 'ふつうの道']
    rows = [{'path': p, 'c': STREET_COLOR[k], 'tip': f'{n}（{k}）\n店: {c}\n長さ: {m:,.0f}m'} for n, k, c, m, g in zip(v['通りの名前'], v['通りの種類'], v['店の数'], v['長さ(m)'], v['g']) for p in (sum((back(q) for q in shapely.get_parts(g)), []))]
    colr = [STREET_COLOR.get(k, [150, 160, 172]) for k in where]
    nm = df[pick_name(df)].astype(str).to_numpy()[at]
    lay = ([pdk.Layer('PathLayer', pd.DataFrame(rows), get_path='path', get_color='c', width_min_pixels=5, opacity=.7, pickable=True)] if rows else []) + [points(la[shop], lo[shop], colr, [f'{n}\n{w}' for n, w in zip(nm, where)], 4)]
    draw(lay, la[shop], lo[shop])
    legend([(STREET_COLOR[k], k) for k in STREET_COLOR if k in set(where) | set(v['通りの種類'])] + [([150, 160, 172], 'そのほかの店')], '通りの種類')
    if fid != 'sample' and not len(v):
        st.info('商店街や歩行者専用道路が見つかりませんでした。OpenStreetMap に登録されていないことがあるので、「ふつうの道も入れて」にチェックして、ダウンロードし直してみてください。')
    st.write('**通りごとの店の数**')
    tab = v.drop(columns='g').sort_values('店の数', ascending=False).assign(**{'長さ(m)': lambda d: d['長さ(m)'].round(), '屋根つき': lambda d: np.where(d['屋根つき'], '○', ''), '歩行者専用': lambda d: np.where(d['歩行者専用'], '○', '')})
    show(tab.head(200), hide_index=True)
    download(tab, 'streets.csv')
    if kind and len(c0) > 1:
        st.write(f'**通りの種類ごとの、{kind}の割合（%）**')
        x = pd.crosstab(pd.Series(kv, name=kind), pd.Series(where, name='通り'), normalize='columns').mul(100).round(1)
        x['全体'] = (pd.Series(kv).value_counts(normalize=True) * 100).round(1)
        show(x.sort_values('全体', ascending=False).reset_index())
        st.caption('全体より割合が大きい種類は、その通りに多い店です。')
    st.caption('商店街は、通りの名前（商店街・銀座・横丁など）と、OpenStreetMap の登録で見分けています。登録されていない商店街は出てきません。')
    new = pd.DataFrame({'通りの種類': None, '通りの名前': None, '通りまでの距離(m)': np.nan}, index=df.index)
    ix = df.index[at]
    new.loc[ix, '通りの種類'] = where
    hit = (idx >= 0) & (where != 'そのほか')
    new.loc[ix[hit], '通りの名前'] = T['通りの名前'].to_numpy(object)[idx[hit]]
    new.loc[ix[hit], '通りまでの距離(m)'] = dist[hit].round(1)
    add_cols(df, new, '商店街・歩行者道路')


# ---------- 最短ルート ----------
def hm(sec):
    m = int(round(sec / 60))
    return f'{m // 60}時間{m % 60}分' if m >= 60 else f'{m}分'


def page_route(df, la, lo):
    st.caption('回る場所を選ぶと、一番短くなる順番と、通る道を出します。2か所なら、その間の最短経路になります。')
    ok = np.isfinite(la) & np.isfinite(lo)
    need(ok.any(), '位置の入った行がありません')
    n0 = S.get('load_no', 0)
    d, y, x = df[ok].reset_index(drop=True), la[ok], lo[ok]
    kind = next((c for c in ('種類', '業種', '分類') if c in d), None)
    nm = d[pick_name(d)].astype('string').fillna('（名前なし）')
    lab = nm + ('（' + d[kind].astype('string').fillna('種類なし') + '）' if kind else '')
    dup = lab.duplicated(keep=False)
    lab = lab.where(~dup, lab + ' #' + pd.Series(np.arange(1, len(d) + 1)).astype(str)).tolist()
    idx = range(len(d))
    # 出発地
    if st.radio('出発地', ['一覧から選ぶ', '緯度・経度を入れる'], horizontal=True, key='rt:s').startswith('一覧'):
        s = st.selectbox('出発する場所', idx, format_func=lambda i: lab[i], key=f'rt:s{n0}')
        sy, sx, sname, skip = y[s], x[s], nm[s], {s}
    else:
        t = st.text_input('緯度, 経度', placeholder='例: 35.7056, 139.6360', help='Googleマップで場所を長押しすると出る数字を、そのまま貼り付けます')
        v = re.findall(r'-?\d+(?:\.\d+)?', unicodedata.normalize('NFKC', t))
        need(len(v) == 2 and JP[0] < float(v[0]) < JP[1] and JP[2] < float(v[1]) < JP[3], '「緯度, 経度」の順に、日本の中の場所を入れてください')
        sy, sx, sname, skip = float(v[0]), float(v[1]), '出発地', set()
    # 回る場所
    far = dist_m(sy, sx, y, x)
    near = [int(i) for i in np.argsort(far, kind='stable') if int(i) not in skip]   # 出発地から近い順
    ways = ['合計が一番短くなるように、アプリが選ぶ', '出発地から近い順に選ぶ', '自分で選ぶ']
    pickup = ways.index(st.radio('回る場所', ways, key='rt:w'))
    if pickup < 2:
        a, b = st.columns(2)
        cand = np.array([i not in skip for i in idx])
        if kind:
            use = a.multiselect(f'{kind}（空なら全部）', values_of(d[kind]), key=f'rt:k{n0}')
            if use:
                cand &= d[kind].astype('string').str.strip().isin(use).fillna(False).to_numpy(bool)
        want = None   # 種類ごとの数 {種類: 数}
        if kind:
            ks0 = d[kind].astype('string').str.strip()
            if b.radio('数の決め方', ['全部で何か所', '種類ごとに決める'], horizontal=True, key='rt:m').startswith('種類'):
                need(use, f'左の「{kind}」で、回りたい種類を選んでください（いくつでも）。例: 駅、神社、ラーメン、コンビニ')
                st.caption('種類ごとの、回る数（合わせて30か所まで）')
                have = {k: int((cand & (ks0 == k).fillna(False).to_numpy(bool)).sum()) for k in use}
                cc = st.columns(3)
                want = {k: cc[q % 3].number_input(k, 0, 30, 1, key=f'rt:q{n0}:{k}') for q, k in enumerate(use)}
                few = [f'{k}（{have[k]}か所しかない）' for k in use if want[k] > have[k]]
                if few:
                    st.warning('データにある分だけ回ります: ' + '、'.join(few))
                want = {k: min(v, have[k]) for k, v in want.items() if min(v, have[k])}
                need(want, '回る数を1以上にしてください')
                need(sum(want.values()) <= 30, f'合わせて{sum(want.values())}か所です。30か所までに減らしてください')
        num = sum(want.values()) if want else b.number_input('何か所回るか', 1, 30, 10)
        stop = [i for i in near if cand[i]]
        need(stop, '回る場所の候補がありません')
        if len(stop) < num:
            st.warning(f'候補が{len(stop)}か所しかないので、全部を回ります。')
        one = min(num, len(stop)) == 1

        def nearest(c):
            """近い順の候補 c から、決めた数だけ取る"""
            if not want:
                return c[:num]
            return [i for i in c if i in {j for k, v in want.items() for j in [q for q in c if ks0[q] == k][:v]}]
        pool = stop
        if pickup == 1:
            stop = nearest(stop)
    else:
        stop = st.multiselect('回る場所（30か所まで。近い順に並んでいます。選ぶ順番は気にしなくて大丈夫です）', near, format_func=lambda i: f'{lab[i]} {far[i]:,.0f}m' if far[i] < 1000 else f'{lab[i]} {far[i] / 1000:,.1f}km', max_selections=30, key=f'rt:l{n0}')
        need(stop, '回る場所を選んでください')
        one = len(stop) == 1
    a, b = st.columns(2)
    how = a.radio('終わり方', ['出発地に戻る', 'どこで終わってもよい', '最後の場所を決める'], index=1 if one else 0, key=f'rt:e{one}')
    end = 'back' if how.startswith('出発') else None
    goal = 0   # 最後の場所を、回る数とは別に足したか
    if how.startswith('最後'):
        if pickup == 2:
            end = 1 + b.selectbox('最後に行く場所', range(len(stop)), format_func=lambda i: lab[stop[i]])
        else:
            fin = b.selectbox('最後に行く場所（回る数には入れません）', near, format_func=lambda i: lab[i], key=f'rt:g{n0}')
            pool = [i for i in pool if i != fin]
            stop = pool if pickup == 0 else nearest(pool)
            goal = 1
    if pickup == 0:
        # 候補が多いときは、出発地（と最後の場所）に近い300か所から選ぶ
        ey, ex = (y[fin], x[fin]) if goal else (sy, sx)
        stop = sorted(stop, key=lambda i: far[i] + float(dist_m(ey, ex, y[i], x[i])))
        if want:   # 種類ごとに同じくらいの数を、候補に残す
            names = list(want)
            stop = [i for k in names for i in [q for q in stop if ks0[q] == k][:max(300 // len(names), want[k])]]
            grp, quota = [names.index(ks0[i]) for i in stop], [want[k] for k in names]
        else:
            stop, grp, quota = stop[:300], None, int(num)
        if len(stop) > num:
            ky, kx = np.r_[sy, y[stop], ey], np.r_[sx, x[stop], ex]
            K = dist_m(ky[:, None], kx[:, None], ky[None], kx[None])
            if end is None:
                K[:, -1] = 0   # どこで終わってもよい
            key = (K.round(2).tobytes(), str(quota), str(grp))
            if S.get('rt_pk') != key:
                with st.spinner('一番短くなる組み合わせを探しています…'):
                    S.rt_ps, S.rt_pk = best_set(K, quota, grp), key
            stop = [stop[i - 1] for i in S.rt_ps]
        stop = sorted(stop, key=lambda i: far[i])
    if goal:
        stop = stop + [fin]
        end = len(stop)
    Y, X = np.r_[sy, y[stop]], np.r_[sx, x[stop]]
    name = [str(sname)] + [str(nm[i]) for i in stop]
    mode = b.radio('移動', ['徒歩', '自転車', '車'], horizontal=True)
    a, b, c = st.columns(3)
    speed = a.number_input('速さ（時速km）', 1., 80., {'徒歩': 4.8, '自転車': 12., '車': 20.}[mode], key=f'rt:v{mode}', help='徒歩4.8kmは、不動産の表示と同じ「1分80m」です。車で道路データを使うときは、道の種類ごとの速さで計算するので、ここの値は使いません')
    stay0 = b.number_input('1か所の滞在（分）', 0, 600, 0)
    t0 = c.time_input('出発の時刻', value=pd.Timestamp('2000-01-01 10:00').time())
    # 滞在時間（番号は Y・X と同じ。0番は出発地）
    stay = np.r_[0, np.full(len(stop), stay0)].astype(float)
    if goal:
        stay[-1] = 0   # 最後に行く場所は、着いたら終わり
    if st.checkbox('滞在時間を、種類や場所ごとに変える', key='rt:d'):
        ks = d[kind].astype('string').fillna('種類なし').tolist() if kind else None
        by = {}
        if kind:
            todo = list(dict.fromkeys(ks[i] for i in stop[:len(stop) - goal]))
            st.caption(f'{kind}ごとの滞在（分）')
            cc = st.columns(3)
            for q, k in enumerate(todo):
                by[k] = cc[q % 3].number_input(k, 0, 1440, stay0, key=f'rt:dk{n0}:{k}:{stay0}')
        with st.expander('場所ごとに変える', expanded=not kind):
            cc = st.columns(2)
            for q, i in enumerate(stop):
                v = 0 if goal and q == len(stop) - 1 else by.get(ks[i], stay0) if kind else stay0
                stay[q + 1] = cc[q % 2].number_input(lab[i], 0, 1440, v, key=f'rt:di{n0}:{i}:{v}')
    # 道のり
    net = st.radio('道のりの計算', ['直線から見積もる（準備なし）', '道路データを使う（正確）'], horizontal=True, key='rt:n').startswith('道路')
    n = len(Y)
    if net:
        from scipy.sparse.csgraph import dijkstra
        if st.checkbox('サンプルの道路を使う（架空）', value=S.name.startswith('サンプル'), key='rt:r'):
            fid = 'sample'
        else:
            with st.expander('道路データのダウンロード方法（無料）', expanded=True):
                q = road_query(Y, X, mode)
                wide = float(dist_m(Y.min(), X.min(), Y.max(), X.max())) / 1000
                if wide > 20:
                    st.warning(f'回る範囲が約{wide:.0f}kmと広いので、ダウンロードに失敗するかもしれません。15kmくらいまでがおすすめです。')
                st.markdown('上で選んだ場所のまわりの道路だけを、ダウンロードできます。')
                st.link_button('道路の検索ページを開く（Overpass turbo）', 'https://overpass-turbo.eu/?Q=' + quote(q, safe=''))
                st.markdown('''1. 開いたページで「実行（Run）」を押す。データが大きいという確認が出たら、続けるを選ぶ
2. 「エクスポート（Export）」→「GeoJSON」の「ダウンロード（download）」を押す
3. 保存したファイルを、下で選ぶ

回る場所を遠くに変えたときは、ダウンロードし直します。データの出典: © OpenStreetMap contributors（[ODbL](https://www.openstreetmap.org/copyright)）''')
                st.code(q, language=None)
            up = st.file_uploader('道路データ（GeoJSON）', type=['geojson', 'json', 'zip'], key='rt:up')
            need(up, '道路データを選んでください')
            fid = up.file_id
        fast = mode == '車' and st.checkbox('高速道路も使う', key='rt:f')
        like = mode == '徒歩' and st.checkbox('商店街・歩行者専用道路を優先して歩く', key='rt:lk', help='少し遠回りになっても、商店街・歩行者専用道路・アーケードを選びます。道のりは、実際の長さで出します')
        if S.get('rt_id') != (fid, mode, fast, like):
            with st.spinner('道路を読んでいます…'):
                try:
                    S.rt_g, S.rt_id = road_graph(sample_roads() if fid == 'sample' else read_ways(up.getvalue(), up.name), mode, fast, like), (fid, mode, fast, like)
                except Exception as e:
                    st.error(f'読み込めませんでした: {e}')
                    st.stop()
        g = S.rt_g
        off, at = tree(g['xy'][g['main'], 1], g['xy'][g['main'], 0]).query(np.radians(np.c_[Y, X]))
        off, at = off[:, 0] * R, g['main'][at[:, 0]]
        bad = [name[i] for i in range(n) if off[i] > 200]
        if bad:
            st.warning(f'道から200m以上離れている場所があります: {"、".join(bad[:5])}。道路データの範囲の外かもしれません。今の場所でダウンロードし直すと直ります。')
        W, prev = dijkstra(g['G'], indices=at, return_predecessors=True)
        D = W[:, at] + (off[:, None] + off[None, :]) / (1 if mode != '車' else 10 / 3.6)   # 道までの間も足す
        np.fill_diagonal(D, 0)

        def path(i, j):
            k, o = at[j], []
            while k >= 0 and k != at[i]:
                o.append(k)
                k = prev[i, k]
            p = g['xy'][[at[i]] + o[::-1]]
            m = float(dist_m(p[:-1, 1], p[:-1, 0], p[1:, 1], p[1:, 0]).sum()) if len(p) > 1 else 0.
            m += off[i] + off[j]
            return np.r_[[[X[i], Y[i]]], p, [[X[j], Y[j]]]], m, D[i, j] if mode == '車' else m / (speed / 3.6)
    else:
        D = dist_m(Y[:, None], X[:, None], Y[None], X[None]) * ROAD_FACTOR
        path = lambda i, j: (np.array([[X[i], Y[i]], [X[j], Y[j]]]), float(D[i, j]), D[i, j] / (speed / 3.6))
    key = (D.round(3).tobytes(), end)
    if S.get('rt_key') != key:   # 滞在時間などを変えただけなら、順番は計算し直さない
        S.rt_o, S.rt_key = best_order(D, end), key
    o = S.rt_o
    back = [0] if end == 'back' else []
    base = list(range(n)) if not isinstance(end, int) else [k for k in range(n) if k != end] + [end]
    cost = lambda q: sum(D[i, j] for i, j in zip(q, q[1:]))

    def make(order):
        """順番 → 道・道のり・時間・時刻の表"""
        t = order + back
        leg = [path(i, j) for i, j in zip(t, t[1:])]
        now, cum, rows = pd.Timestamp.combine(pd.Timestamp('2000-01-01'), t0), 0., [('発', name[0], t0.strftime('%H:%M'), None, None, None, None, 0., Y[0], X[0])]
        for k, (j, v) in enumerate(zip(t[1:], leg), 1):
            now += pd.Timedelta(seconds=v[2])
            cum += v[1]
            last = bool(back) and k == len(leg)
            come = now.round('min').strftime('%H:%M')
            now += pd.Timedelta(minutes=0 if last else stay[j])
            rows.append(('戻る' if last else str(k), name[j], come, None if last else int(stay[j]), None if last else now.round('min').strftime('%H:%M'), round(v[1]), max(1, round(v[2] / 60)) if v[1] > 1 else 0, round(cum / 1000, 2), Y[j], X[j]))
        tab = pd.DataFrame(rows, columns=['順番', '場所', '着く時刻', '滞在(分)', '出る時刻', '前からの道のり(m)', '前からの時間(分)', 'ここまで(km)', '緯度', '経度'])
        if not stay.any():
            tab = tab.drop(columns=['滞在(分)', '出る時刻'])
        return {'order': order, 'tour': t, 'leg': leg, 'dist': cum, 'sec': sum(v[2] for v in leg), 'end': now, 'tab': tab}
    best = make(o)
    # 希望ルート
    wish = None
    if len(stop) > 1 and st.checkbox('希望の順番と比べる', key='rt:c'):
        can = [k for k in range(1, n) if k != end]
        w = st.multiselect('行きたい順にタップしてください', can, format_func=lambda k: lab[stop[k - 1]], placeholder='1番目から順に選ぶ', key=f'rt:h{n0}:{stop}:{end}')
        st.caption('途中まででも大丈夫です。選んでいない場所は、その後を一番短い順番で回ります。' + (f'最後は「{name[end]}」です。' if isinstance(end, int) else ''))
        if w:
            rest = [k for k in can if k not in w]
            tail = [0] if end == 'back' else [end] if isinstance(end, int) else []
            m = [w[-1]] + rest + tail   # 最後に選んだ場所から、残りを回って終わりまで
            sub = [m[k] for k in best_order(D[np.ix_(m, m)], len(m) - 1 if tail else None)]
            wish = make([0] + w[:-1] + (sub[:-1] if end == 'back' else sub))
    items = [('回る場所', f'{len(stop) - goal}か所' + ('＋最後' if goal else ''))]
    if wish is None:
        items += [('道のり', f'{best["dist"] / 1000:,.2f}km'), ('移動の時間', hm(best['sec']))]
        if stay.any():
            items += [('滞在の合計', hm(stay.sum() * 60)), ('全部の時間', hm(best['sec'] + stay.sum() * 60))]
        if len(stop) > 2 and cost(base + back) > 0:
            c0, c1 = cost(base + back), cost(best['tour'])
            items.append(('近い順に回るのと比べて' if pickup < 2 else '選んだ順のままと比べて', f'-{(1 - c1 / c0) * 100:.0f}%' if c1 < c0 * .995 else '同じ'))
        metrics(items)
        R_ = best
    else:
        dm, ds = wish['dist'] - best['dist'], (round(wish['sec'] / 60) - round(best['sec'] / 60)) * 60   # 表に出る分の差と合わせる
        plus = lambda v, t: 'ほぼ同じ' if abs(v) < 30 else ('+' if v > 0 else '-') + t
        gap = plus(ds, hm(abs(ds)))
        st.write('**最短ルートと希望ルートの比較**')
        clock = lambda e: (f'{(e.normalize() - pd.Timestamp("2000-01-01")).days}日後の' if e.normalize() > pd.Timestamp('2000-01-01') else '') + e.strftime('%H:%M')
        show(pd.DataFrame({'': ['道のり', '移動の時間', '滞在の合計', '全部の時間', '終わる時刻'],
                           '最短': [f'{best["dist"] / 1000:,.2f}km', hm(best['sec']), hm(stay.sum() * 60), hm(best['sec'] + stay.sum() * 60), clock(best['end'].round('min'))],
                           '希望': [f'{wish["dist"] / 1000:,.2f}km', hm(wish['sec']), hm(stay.sum() * 60), hm(wish['sec'] + stay.sum() * 60), clock(wish['end'].round('min'))],
                           '希望のほうが': [plus(dm, f'{abs(dm) / 1000:,.2f}km'), gap, '同じ', gap, gap]}), hide_index=True)
        R_ = wish if st.radio('くわしく見るルート', ['最短', '希望'], horizontal=True, key='rt:q') == '希望' else best
    if pickup == 0:
        st.caption('場所の組み合わせは、直線の距離で選んでいます。' + ('そのあとの順番と道は、道路データで計算しています。' if net else ''))
    # 地図（くわしく見る方を上に、番号つきで出す）
    BLUE, ORANGE = [31, 78, 134], [217, 130, 43]
    lay = []
    for v, c, w in sorted([(best, BLUE, 4)] + ([(wish, ORANGE, 4)] if wish else []), key=lambda q: q[0] is R_):
        line = pd.DataFrame({'path': [q[0].round(6).tolist() for q in v['leg']]})
        lay.append(pdk.Layer('PathLayer', line, get_path='path', get_color=c, width_min_pixels=w if v is R_ else 9, opacity=.85 if v is R_ else .45, cap_rounded=True, joint_rounded=True))
    o, tour, main = R_['order'], R_['tour'], ORANGE if R_ is wish else BLUE
    mark = [str(k) if k else '発' for k in range(n)]
    pos = pd.DataFrame({'lo': X[o], 'la': Y[o], 't': mark})
    lay += [points(Y[o], X[o], [[200, 60, 50]] + [main] * (n - 1), [f'{m}: {name[i]}' + (f'（{stay[i]:.0f}分）' if stay[i] else '') for m, i in zip(mark, o)], 13),
            pdk.Layer('TextLayer', pos, get_position='[lo, la]', get_text='t', get_size=15, get_color=[255, 255, 255])]
    allp = np.concatenate([q[0] for v in (best, wish) if v for q in v['leg']])
    draw(lay, allp[:, 1], allp[:, 0])
    if wish:
        legend([(BLUE, '最短ルート'), (ORANGE, '希望ルート')], '線の色')
    out = R_['tab']
    show(out, hide_index=True)
    st.caption(('道路データの上での計算です。' + ('車は、早く着く道を選びます。曲がってはいけない交差点・渋滞・時間帯の規制は入っていません。' if mode == '車' else '坂・信号待ち・工事は入っていません。')) if net else f'道のりは、直線の{ROAD_FACTOR}倍で見積もっています。川や線路で遠回りになる所は、道路データを使うと正確です。')
    if len(stop) > 12:
        st.caption('13か所からは、ほぼ最短の順番です（全部の順番を調べきれないため、もっと短い順番が残っていることがあります）。')
    # Google マップ（スマホのブラウザは、途中の場所が3つまで）
    st.write('**Googleマップで道案内**')
    pt_ = lambda i: f'{Y[i]:.6f},{X[i]:.6f}'
    for k in range(0, len(tour) - 1, 4):
        c = tour[k:k + 5]
        u = 'https://www.google.com/maps/dir/?api=1&origin=' + quote(pt_(c[0])) + '&destination=' + quote(pt_(c[-1])) + ('&waypoints=' + quote('|'.join(map(pt_, c[1:-1]))) if len(c) > 2 else '') + '&travelmode=' + {'徒歩': 'walking', '自転車': 'bicycling', '車': 'driving'}[mode]
        z = lambda q: '出発' if q == 0 else '戻る' if back and q == len(tour) - 1 else str(q)
        st.link_button(f'{z(k)} → {z(k + len(c) - 1)} を開く', u)
    st.caption('順番はこの画面のとおりですが、通る道は Google マップが選び直します。')
    if wish:   # 比べているときは、2つのルートを1つのファイルに入れる
        out = pd.concat([best['tab'].assign(ルート='最短'), wish['tab'].assign(ルート='希望')], ignore_index=True)
    download(out, 'route.csv', '順番の表をCSVで保存')


# ---------- 3. 近くの施設 ----------
def page_near(df, la, lo):
    st.caption('今の表の1行ごとに、2つ目のデータ（駅・競合店・施設など）までの距離と、近くにある数を計算します。')
    ok = np.isfinite(la) & np.isfinite(lo)
    kc = next((c for c in ('種類', '業種', '分類', '元のファイル') if c in df and df[c].nunique() > 1), None)
    own = None   # 相手が今の表の中の行のとき、その行の番号（自分自身を数えないため）
    if kc and st.radio('相手のデータ', ['別のファイル', '今の表の中から選ぶ'], index=int('元のファイル' in df), horizontal=True, key=f'near:src{S.get("load_no", 0)}').startswith('今'):
        s = df[kc].astype('string').str.strip()
        vals = values_of(df[kc])
        a, b = st.columns(2)
        to = a.multiselect(f'距離を測る相手（{kc}）', vals, default=['駅'] if '駅' in vals else [], key=f'near:to{S.get("load_no", 0)}')
        need(to, '「距離を測る相手」を選んでください。例: 駅')
        rest = [v for v in vals if v not in to]
        me = b.multiselect(f'調べる側（{kc}、空なら相手以外の全部）', vals, key=f'near:me{S.get("load_no", 0)}')
        own = np.flatnonzero(ok & s.isin(to).fillna(False).to_numpy(bool))
        ok &= s.isin(me or rest or to).fillna(False).to_numpy(bool)
        need(len(own) and ok.any(), '位置の入った行がありません')
        d2, a2, o2 = df.iloc[own].reset_index(drop=True), la[own], lo[own]
        need(len(own) > 1 or not np.isin(np.flatnonzero(ok), own).any(), '相手が自分だけなので、計算できません')
    else:
        d2, a2, o2 = second('near', '施設などのデータ', sample_second)
    num = cols_of(d2)[0]
    name = pick('施設の名前の列', list(d2.columns), ['S12_001', '駅名', '施設名', '店名', '名前', '名', 'name'], key='near:n')
    rs = numbers(st.text_input('数える範囲（m、カンマ区切り）', '500, 1000'))
    v = st.selectbox('範囲内で合計する数値（任意）', ['（なし）'] + [c for c in num if c not in ('緯度', '経度')])
    pre = st.text_input('列名の頭に付ける言葉', '・'.join(to)[:20] if own is not None else '施設').strip()
    q = np.radians(np.c_[la[ok], lo[ok]])
    T = tree(a2, o2)
    dist, idx = T.query(q, k=1 if own is None else min(2, len(a2)))
    at = np.flatnonzero(ok)
    if own is not None and dist.shape[1] > 1:   # 一番近いのが自分自身なら、2番目を使う
        # 同じ場所に重なっていると自分が2番目に来ることもあるので、どちらが自分かで決める
        k = (own[idx[:, 0]] == at).astype(int)
        dist, idx = dist[np.arange(len(at)), k][:, None], idx[np.arange(len(at)), k][:, None]
    new = pd.DataFrame(index=df.index)
    new.loc[ok, f'{pre}_最寄りまでの距離(m)'] = (dist[:, 0] * R).round(1)
    new[f'{pre}_最寄りの名前'] = None
    new.loc[ok, f'{pre}_最寄りの名前'] = d2[name].astype(str).to_numpy()[idx[:, 0]]
    for r in rs:
        hits = T.query_radius(q, r / R)
        if own is not None:
            hits = [h[own[h] != i] for h, i in zip(hits, at)]
        new.loc[ok, f'{pre}_{r:g}m以内の数'] = [len(h) for h in hits]
        if v in num:
            w = d2[v].fillna(0).to_numpy(float)
            new.loc[ok, f'{pre}_{r:g}m以内の{v}'] = [w[h].sum() for h in hits]
    d0 = new.iloc[:, 0]
    metrics([('最寄りまでの距離（中央値）', f'{d0.median():,.0f}m'), (f'{rs[0]:g}m以内に施設がある行', f'{(d0 <= rs[0]).sum() / ok.sum():.1%}')])
    col, leg = colors_for(d0)
    col = [c for c, k in zip(col, ok) if k]
    draw([points(la[ok], lo[ok], col, tips(new[ok].fillna('-'), list(new.columns))), points(a2, o2, [[200, 60, 50]], [f'{name}: {x}' for x in d2[name]], 8)], np.r_[la[ok], a2] if own is not None else la, np.r_[lo[ok], o2] if own is not None else lo)
    legend(leg + [([200, 60, 50], '施設')], '最寄りまでの距離（m）')
    st.caption('距離は直線距離です。道のりは、これより長くなります。' + ('' if own is not None else '別のファイルに同じ店が入っていると、自分自身が最寄り（0m）になります。'))
    show(df.iloc[:, :3].join(new)[ok].head(200))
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
    peek(pd.DataFrame(g.drop(columns='geometry')), '区域のデータ')
    keys = st.multiselect('区域の名前の列（複数選ぶとつなげます）', at, default=[c for c in ('N03_001', 'N03_003', 'N03_004', 'N03_005') if c in at and g[c].notna().any()] or [next((c for h in ['区域名', '市区町村', '名', 'name'] for c in at if h.lower() in c.lower()), at[0])])   # 国土数値情報の行政区域は、同じ名前の区（中央区など）がまざらないように都道府県名からつなげる
    need(keys, '名前の列を選んでください')
    g['_n'] = g[keys].astype('string').fillna('').agg(' '.join, axis=1).str.split().str.join(' ')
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


# ---------- 使い方（「❓ 使い方」を押したときだけ出る） ----------
START = '''**この順番で使います**

1. 「データを選ぶ」でファイルを選ぶ（はじめてなら「サンプルデータで試す」）
2. 「データの中身」で、列を確かめる
3. 地図が出なければ、「位置に使う列」を選び直す
4. 知りたい処理を選ぶ

**どの処理を使う？**

| 知りたいこと | 処理 |
|---|---|
| どんなデータ？ | データの中身 |
| 住所しかない | 住所から位置 |
| どこにある？ | 地図 |
| 500mごとに数えたい | メッシュ集計 |
| 人が多いのに店が少ない場所は？ | 人口と店 |
| 1万人あたりのコンビニの数は？ | 人口と店 |
| 人がたくさん通る場所は？ | 人の流れ |
| 商店街の店はどれ？ | 商店街・歩行者道路 |
| どの順番で回ると短い？ | 最短ルート |
| 駅まで何m？近くに何店？ | 近くの施設 |
| この店の1km以内は？ | 商圏 |
| 市区町村別に数えたい | 区域ごと |
| どこに固まっている？ | 密集エリア |

**使えるデータ**
- 緯度・経度の列があるCSV・Excel
- 住所の列があるCSV・Excel（先に「住所から位置」で緯度・経度を付ける）
- メッシュコードの列があるCSV・Excel
- OpenStreetMap の店（最初の画面の「店のデータをダウンロードする」から）
- GeoJSON、シェープファイルのzip、e-Stat のメッシュ統計（zipのまま）

**地図の動かし方**: 2本の指で広げると拡大、点を押すと中身が出ます。背景は「地図の背景」で変えられます。
'''
TROUBLE = '''**地図が出ない・点がない**
- 「データの中身」で、緯度（35など）と経度（139など）の列があるか見る
- 「位置に使う列」を開いて、選び直す。緯度と経度が逆になっていないかも確かめる

**背景だけ出ない**: 通信が切れているか、国土地理院のサーバーが混んでいます。「地図の背景」を別のものに変えてみてください

**2つのデータをいっしょに使いたい**: 「データを選ぶ」で、両方のファイルを選びます。駅とラーメン屋のような、ちがう形のデータも「名前・種類・緯度・経度」をそろえて1つの表にします。人口などのメッシュ統計だけは別で、「人口と店」の画面で選びます

**自動で読み込めない**: 公式サイトが混んでいるか、場所が変わっています。公式のページからダウンロードして「ファイルを選ぶ」で使えます。zipをアプリと同じ場所の data フォルダに置くと、次からはそこから読みます

**住所しかない**: 「住所から位置」で、緯度・経度の列を付けられます

**住所を調べられない（インターネットで調べる場合）**: 住所検索のサービスが混んでいるか、通信が切れています。数分から数時間おいて、もう一度押してください。調べ終わった分は残っています。急ぐときは「ダウンロードした住所データ」に切り替えます

**重い**: 件数をしぼるか、行政区域は使う都道府県だけのファイルにします

**まちがえて列を足した**: 「1つ前に戻す」を押します

**作業が消えた**: ページを閉じたり、しばらく放っておくと、中身は消えます。画面の一番下の「今の表をCSVで保存」で残してください

**会社のデータ**: インターネットに公開した版では、選んだファイルが外部のサーバーに送られます。顧客の住所などは入れないでください
'''
HELP = {
'データの中身': '''
**できること**: 読み込んだ表を、検索したりしぼり込んだりして確かめます。位置が読めないデータでも使えます。

**使い方**
- **表を見る**: 「文字で探す」は全部の列が対象です。「列でしぼり込む」で、値や範囲を決められます
- **この行だけを地図で見る**: しぼり込んだ行だけを地図に出します
- **列の一覧**: 種類・欠損・範囲。緯度と経度の範囲がおかしくないかを見ます
- **値の内訳**: 列ごとに、どの値が何件あるか

しぼり込みは見るためだけのもので、ほかの処理には影響しません。しぼった行だけで分析したいときは、「この行をCSVで保存」してから選び直します。
''',
'住所から位置': '''
**できること**: 住所の列から緯度・経度を調べて、表に付けます。付けた後は、ほかの処理が全部使えます。

**調べ方は2つ**

| 調べ方 | 向いているとき |
|---|---|
| ダウンロードした住所データ | 住所を外に送りたくない。件数が多い |
| インターネットで調べる | 準備なしですぐ使いたい。全国の住所が少しずつある |

**手順**
1. 「調べ方」を選ぶ。住所データを使うなら、使う県のzipを選ぶ。インターネットなら、規約に同意する
2. 「住所の列」を確かめる（都道府県と市区町村が別の列なら、順番に選ぶ）
3. 都道府県の無い住所なら「頭に付ける言葉」を入れる
4. 判定を見て、だめだった住所を直す
5. 「今の表に緯度・経度を付ける」を押す

**判定の見方**
- **OK**: 1か所に決まりました
- **候補が複数**: 同じ地名がほかの場所にもあります。都道府県を足します
- **町名を確認**: 町名の途中までしか合いません。似た名前の、ちがう町かもしれません
- **大まかすぎる**: 区や市までしか分かりませんでした
- **データに無い県**: その県の住所データを足します
- **見つからない**: 書きまちがいか、住所ではありません

**注意**
- インターネットで調べると、住所が東京大学のサービスに送られます。顧客や応募者の住所は、会社の許可なしに送らないでください
- OKでも、番地が見つからず丁目や町の中心になっていることがあります。「住所のくわしさ」で確かめます
''',
'地図': '''
**できること**: データを地図に出し、値で色や大きさを変えます。

**手順**
1. 「色分け」で列を選ぶ（業種・売上など）
2. 必要なら「点の大きさ」も選ぶ

**見方**
- 数値の色分けは、濃いほど大きい値です。5段階で、それぞれの件数がだいたい同じになるように分けています
- **同じ位置の行**: 点が重なって1つに見えています。多いときは「メッシュ集計」の方が正しく見えます
- **日本の外**: 緯度と経度のまちがいの候補です
''',
'メッシュ集計': '''
**できること**: 地図を同じ大きさの四角に区切り、四角ごとに数えます。広さがそろうので、場所どうしを公平に比べられます。

**手順**
1. 「メッシュの大きさ」を選ぶ（街なかなら500m、広い範囲なら1kmか10km）
2. 「集計するもの」を選ぶ
3. 周りもまとめて見たいときは「周りの8メッシュも含めた値」をONにする
4. 「今の表に列を追加する」で、元の表にも付けられます

**見方**: 周辺9メッシュの値は、自分の四角と周りの8つを合わせたものです。人の流れは四角の境目で切れないので、周りも含めた方が実態に近いことがあります。

**注意**
- データが1件もない四角は、表に出ません
- 予測したい列そのものを集計して特徴量にすると、答えが漏れます
''',
'人口と店': '''
**できること**: 店の数と、e-Stat の人口などを、同じメッシュで重ねます。人が多いのに店が少ない場所を探せます。

**手順**
1. 店のデータ（OpenStreetMap など）を「データを選ぶ」で読む
2. 「人口と店」を開き、「この場所の人口を読み込む」を押す（ファイルを選んでもよい）
3. 数える店の種類をしぼる
4. 地図と「人が多いのに店が少ない場所」を見る

**見方**
- **1店あたりの人口**: 多いほど、1つの店に対して人が多い場所です
- **率**: 「コンビニ率（1万人あたり）」のように、人口に対する店の数を種類ごとに出します。単位は1万人・1,000人・1人から選べます
- **店が0**: 地図では灰色です。表では一番上に出ます
- **周りの8メッシュも含める**: となりの店にも行けるので、ふつうはこちらを使います

**注意**
- OpenStreetMap は、店の登録もれや、つぶれた店が残っていることがあります。店が0でも、本当に無いとは限りません
- 人口は住んでいる人の数です。オフィス街や駅前では、昼にいる人の数とは大きくちがいます
''',
'人の流れ': '''
**できること**: 500mごとに、1日にどれくらいの人が来るかを見積もります。実測のデータ（1km）も見られます。

**手順**
1. 「駅と人口から見積もる」を選ぶ
2. 人口と駅を用意する。どちらも「自動で読み込む」のボタンで取れます
3. 地図と「人の流れが多いのに、店が少ない場所」を見る

**見積もりの考え方**
- 駅を使う人（乗降客数の半分）と、外に出る住民を、近い所ほど多く来るように分けます
- 「店が多い所ほど、人が集まる」をONにすると、にぎやかな所に多く分けます

**実測を使うとき**: 国土交通省の「全国の人流オープンデータ」は、携帯電話の位置情報から出した滞在人口です。昼と夜、平日と休日を比べられます。無料の登録が必要です。

**注意**: 見積もりは、実際に数えた人数ではありません。場所どうしを比べるために使ってください。
''',
'商店街・歩行者道路': '''
**できること**: 店が、商店街・歩行者専用道路・屋根つきの通りのどこにあるかを付けます。

**手順**
1. 画面のリンクから、通りのデータをダウンロードして選ぶ
2. 地図と「通りごとの店の数」を見る
3. 「今の表に列を追加する」を押すと、通りの種類と名前が付き、ほかの処理でも使えます

**商店街が出てこないとき**: OpenStreetMap に登録されていないことがあります。「ふつうの道も入れて」にチェックすると、店の並び方から「商店街らしい通り」を探します。

**歩くルートで使う**: 「最短ルート」で道路データを使うとき、「商店街・歩行者専用道路を優先して歩く」を選べます。
''',
'近くの施設': '''
**できること**: 今の表の1行ごとに、駅や競合店までの距離と、近くにある数を計算します。

**手順**
1. 相手（駅・施設など）を選ぶ。別のファイルを選ぶか、まとめて読んだときは「今の表の中から選ぶ」で「駅」などを選ぶ
2. 「数える範囲」を決める（歩いて行ける範囲なら500〜1000くらい）
3. 乗降客数などを足したいときは「範囲内で合計する数値」を選ぶ
4. 「今の表に列を追加する」を押す

**見方**: 距離は直線です。徒歩は1分80mで考えると、800mで約10分。実際の道は、これより長くなります。

**便利な使い方**: 駅・競合店・学校など、種類ごとに「列名の頭に付ける言葉」を変えて、何回もくり返せます。
''',
'最短ルート': '''
**できること**: 回る場所を選ぶと、一番短くなる順番・道のり・時間を出します。2か所なら、その間の最短経路です。

**手順**
1. 「出発地」を選ぶ（緯度・経度を貼り付けてもよい）
2. 「回る場所」の選び方を決める
   - **アプリが選ぶ**: 種類と数（10か所など）を決めると、合計の道のりが一番短くなる組み合わせを選びます
   - **近い順**: 出発地から近い所を、順に選びます
   - 上の2つでは、「種類ごとに決める」で「駅1・神社2・ラーメン1」のように数を分けられます
   - **自分で選ぶ**: 行きたい所を一覧から選びます
3. 「終わり方」と「移動」を選ぶ
4. 正確に出したいときは「道路データを使う」にして、画面のリンクから道路をダウンロードする
5. 「Googleマップで道案内」のボタンで、そのまま歩ける

**滞在時間**: 「滞在時間を、種類や場所ごとに変える」をONにすると、「ラーメン40分、神社15分」のように決められます。着く時刻と終わる時刻に入ります。

**希望ルートと比べる**: 「希望の順番と比べる」をONにして、行きたい順にタップします。最短ルートと、道のり・終わる時刻を並べて出します。線は、青が最短、オレンジが希望です。

**見方**
- **道のりの計算**: 直線は、川や線路の遠回りが入らない目安です
- **近い順（選んだ順のまま）と比べて**: 順番を変えただけで、どれだけ短くなったか

**注意**
- 12か所までは本当に一番短い順番、13〜30か所はほぼ最短の順番です
- 坂・信号・渋滞・営業時間は入っていません。店が開いているかは、別に確かめてください
''',
'商圏': '''
**できること**: 1つの場所を中心に、何m以内に何件あるかを調べます。

**手順**
1. 中心を決める（今の表から選ぶか、緯度・経度を入れる）
2. 「半径」を決める
3. 足し合わせたい列があれば「合計する数値」を選ぶ

**見方**
- **累計**: 中心からその距離までの合計
- **1km²あたり**: 広さをそろえた数。外側の輪ほど広いので、件数だけでなくこちらも見ます

**注意**: 円は直線距離です。川・線路・坂があると、実際に来る範囲は狭くなります。中心に選んだ行そのものは数えません。
''',
'区域ごと': '''
**できること**: 市区町村や学区の形を重ねて、区域ごとに数えます。

**手順**
1. 区域のデータを選ぶ（国土数値情報の「行政区域」のzipなど）
2. 「区域の名前の列」を確かめる
3. 「集計するもの」を選ぶ

**見方**
- 広い区域ほど件数は多くなりがちです。比べるときは「1km²あたりの件数」も見ます
- **どこにも入らない行**: 区域の外にあるか、位置のまちがいです

「今の表に列を追加する」を押すと、1行ごとに区域の名前が付きます。
''',
'密集エリア': '''
**できること**: 点が固まっている場所を自動で見つけ、番号を付けます。

**手順**
1. 「となりとみなす距離」を決める（街なかなら200〜500m）
2. 「かたまりとみなす最少の数」を決める
3. 地図を見ながら、2つの数字を調整する

**調整のしかた**
- 全体が1つにつながる → 距離を小さくする
- かたまりが出ない → 距離を大きくするか、最少の数を小さくする

**見方**: 灰色の点は、どのかたまりにも入らなかったものです。番号は件数の多い順です。
'''}


@st.dialog('使い方', width='large')
def show_help(now):
    names = ['はじめに'] + list(HELP) + ['困ったとき']
    k = st.selectbox('見たい項目', names, index=names.index(now) if now in names else 0)
    st.markdown(START if k == 'はじめに' else TROUBLE if k == '困ったとき' else HELP[k])


def title_bar():
    """タイトルと使い方のボタン。データを選ぶ前は「はじめに」、選んだ後は今の処理の説明を最初に出す"""
    with st.container(horizontal=True, vertical_alignment='center', horizontal_alignment='distribute'):
        st.subheader(APP_TITLE or ' ', width='stretch')
        if st.button('❓ 使い方', key='help_btn'):
            show_help((S.get('page') or S.get('last_page') or 'x はじめに').split(' ', 1)[1] if 'df' in S else 'はじめに')


# ---------- 画面 ----------
TYPES = ['csv', 'txt', 'xlsx', 'geojson', 'json', 'zip', 'gpkg']
MAP = '🗺️ 地図'
PAGES = {'📋 データの中身': page_data, '🏠 住所から位置': page_geo, '🗺️ 地図': page_map, '🔲 メッシュ集計': page_mesh, '👥 人口と店': page_pop, '🌊 人の流れ': page_flow, '🛍️ 商店街・歩行者道路': page_street, '📍 近くの施設': page_near, '🚶 最短ルート': page_route, '⭕ 商圏': page_area, '🏙️ 区域ごと': page_poly, '🔥 密集エリア': page_dense}
title_bar()
with st.expander('データを選ぶ', expanded='df' not in S):
    fs = st.file_uploader('いくつでも選べます。CSV・Excel・GeoJSON（OpenStreetMap など）・シェープファイル（zip）・e-Stat のメッシュ統計', type=TYPES, accept_multiple_files=True, key='main_up')
    st.caption('駅とラーメン屋のように、ちがうデータを2つ以上選ぶと、1つの表にまとめます。後からファイルを足すと、付けた列は消えて読み直しになります。')
    fid = tuple(f.file_id for f in fs)
    if fs and S.get('file_id') != fid:
        try:
            got = []
            for f in fs:
                try:
                    t, g = read_any(f.getvalue(), f.name)
                    if t.empty:
                        raise ValueError('データの行がありません')
                except Exception as e:
                    raise ValueError(f'{f.name}: {e}') if len(fs) > 1 else e
                got.append((f.name, t))
            note = S.pop('osm_note', None)
            if len(got) > 1:
                t, note = merge_files(got)
                g = None   # 区域の形は、1つだけ選んだときに使う
            load(t, ' ＋ '.join(n for n, _ in got) if len(got) <= 3 else f'{got[0][0]} など{len(got)}ファイル')
            S.poly, S.file_id, S.msg = g, fid, note
            st.rerun()
        except Exception as e:
            st.error(f'読み込めませんでした: {e}')
    if st.button('サンプルデータで試す'):
        load(sample_main(), 'サンプル（架空の店舗データ）')
        S.poly = None
        st.rerun()
    if st.button('住所のサンプルで試す'):
        load(sample_addr(), 'サンプル（住所の表）')
        S.poly, S.page = None, '🏠 住所から位置'
        st.rerun()
with st.expander('店のデータをダウンロードする（OpenStreetMap）'):
    osm_guide()
with st.expander('駅・バス停をボタンで読み込む'):
    preset_box()
if 'df' not in S:
    st.info('緯度・経度、住所、メッシュコードのどれかの列があるデータを選ぶか、サンプルデータで試してください。')
    st.stop()
st.caption(f'{S.name}　{len(S.df):,}行 × {S.df.shape[1]}列')
with st.expander('位置に使う列'):
    LA, LO = locate(S.df, f'main{S.get("load_no", 0)}')   # データを替えたら、位置の列も選び直す
_k = np.isfinite(LA) & np.isfinite(LO)
S.box = [float(np.quantile(v[_k], q)) for v in (LA, LO) for q in (.005, .995)] if _k.any() else None   # 自動で読み込む範囲
BG = st.selectbox('地図の背景', MAPS, index=MAPS.index(MAP_STYLE) if MAP_STYLE in MAPS else 0)
if S.get('msg'):
    st.success(S.pop('msg'))
if S.history and st.button(f'↩️ 1つ前に戻す（{S.history[-1][0]}）'):
    S.df = S.history.pop()[1]
    if S.get('pos') and not all(c in S.df for c in S.pos):
        S.pos, S.load_no = None, S.get('load_no', 0) + 1   # 住所から付けた位置の列が消えたので、位置の列を選び直す
    st.rerun()
page = st.pills('処理', list(PAGES), default=None if 'page' in S else MAP, key='page') or S.get('last_page', MAP)   # もう一度押して選択が外れても同じ画面のまま
S.last_page = page
st.divider()
# データの中身だけは、位置が読めなくても見られるようにする
need(PAGES[page] in (page_data, page_geo) or (np.isfinite(LA) & np.isfinite(LO)).any(), '位置が読める行がありません。「データの中身」で列を確かめて、「位置に使う列」を選び直してください。住所の列があるときは、「住所から位置」で緯度・経度を付けられます。')
PAGES[page](S.df, LA, LO)
st.divider()
download(S.df, 'gis_data.csv', '今の表をCSVで保存')
