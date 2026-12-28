# GIS（地図）分析アプリ v21（Streamlit）　※ファイル名は gis_app_v11.py のまま変えない  2026-12-24
# 変更履歴
#   v21: 従業者数（経済センサス2021年）も人口といっしょに自動で読み込む。data フォルダに置いた店などのデータを、一覧から選んで開ける。置いた人口が足りない場所は、ネットから補う
#   v20: 「近くの施設」に業種ごとの近さの比較（駅周辺だけ？に答える）、「人口と店」に2つの数の関係（散布図）を追加。OpenStreetMap の種類に、マッサージ・整体と鍼灸・接骨院を追加
#   v19: 「地域バブル」を「地域マップ」に変え、塗り分け（コロプレス図）を追加。人口10万人あたり・1km²あたり・別の列で割った値にも直せる
#   v18: 「密集エリア」で、業種（種類）を選んでかたまりを作れるように。業種ごとに別々に作ることもできる。かたまりの表に業種の内訳を付けた
#   v17: 「地域バブル」を追加。都道府県・市区町村ごとの数値を、丸の大きさで地図に出す（緯度・経度の無い表でもよい）。数値の貼り付けにも対応
#   v16: 地図で一部の駅名が出なかったのを直した（駅を一番先に置き、重なる名前は位置をずらす。入らない名前は小さく出て、拡大すると大きくなる）
#   v15: 地図に、駅名・市区町村名・町名を選んで出せるように。メッシュの表に「場所」「近い駅」を付けた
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

import base64
import csv
import zlib
from concurrent.futures import ThreadPoolExecutor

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
# 【地図に出す名前】何の設定か: 最初に地図に出す名前（画面の「地図に出す名前」でも変えられる）
#   入れ方: '駅名' '市区町村名' '町名' から選んで [ ] の中に並べる  例: ['駅名', '町名']   空（[]）のとき: 名前を出さない
MAP_NAMES = ['駅名', '市区町村名']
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
# 【データを置くフォルダ】何の設定か: よく使うデータを置いておくフォルダ。自動で読み込むデータ（人口・従業者数・駅・バス停）も、先にここを探す。このファイルと同じ場所に作る
#   入れ方: フォルダの名前  例: 'data'   空のとき: フォルダは見ないで、毎回インターネットから取る
#   置くファイル: ダウンロードしたzipを、名前を変えずにそのまま（人口 …T001141….zip、従業者数 …T001162….zip、駅 S12-….zip、バス停 P11-….zip）
#     店などのデータ（csv・xlsx・geojson・json・zip）は、好きな名前で置くと、「データを選ぶ」の一覧に出る  例: 杉並区の店.geojson
DATA_DIR = 'data'
# 【最初に開くデータ】何の設定か: アプリを開いたとき、自動で開くファイル（data フォルダの中のもの）
#   入れ方: ファイルの名前を [ ] の中に並べる  例: ['杉並区の店.geojson']   空（[]）のとき: 何も開かず、選ぶ画面から始まる
START_DATA = []
# 【自動で読み込むデータの場所】何の設定か: ボタンを押したときに取りに行く先。新しい年のデータが出たら、番号を書きかえる
#   入れ方: URL。{code} は1次メッシュの番号、{pref} は都道府県の番号に、自動で置きかわる   空のとき: そのデータはボタンで読み込めない（ファイルは選べる）
URL_POP = 'https://www.e-stat.go.jp/gis/statmap-search/data?statsId=T001141&code={code}&downloadType=2'   # 国勢調査 2020年 500mメッシュ 人口と世帯
URL_WORK = 'https://www.e-stat.go.jp/gis/statmap-search/data?statsId=T001162&code={code}&downloadType=2'   # 経済センサス 2021年 500mメッシュ 産業（大分類）別の事業所数と従業者数
URL_STATION = 'https://nlftp.mlit.go.jp/ksj/gml/data/S12/S12-25/S12-25_GML.zip'   # 国土数値情報 駅別乗降客数（2024年度まで）
URL_BUS = 'https://nlftp.mlit.go.jp/ksj/gml/data/P11/P11-22/P11-22_{pref}_GML.zip'   # 国土数値情報 バス停留所（2022年）
# ================================================================

# 町名の読み込み先（Geolonia 住所データ。{pref} と {city} は自動で置きかわる）。空のとき: 町名は出ない
URL_TOWN = 'https://geolonia.github.io/japanese-addresses/api/ja/{pref}/{city}.json'

# 市区町村の境界の読み込み先（国土数値情報を軽くしたデータ。{code} は県の番号に自動で置きかわる）。空のとき: 市区町村の塗り分けは使えない
URL_CITY = 'https://raw.githubusercontent.com/smartnews-smri/japan-topography/main/data/municipality/geojson/s0010/N03-21_{code}_210101.json'
URL_CITY_ALL = 'https://raw.githubusercontent.com/smartnews-smri/japan-topography/main/data/municipality/geojson/s0001/N03-21_210101.json'   # 県が9つ以上のときに使う、もっと粗い全国のデータ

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
       '美容院・理容店': ('サービス', 'shop', 'hairdresser'), 'エステ・ネイル': ('サービス', 'shop', 'beauty'), 'クリーニング': ('サービス', 'shop', 'dry_cleaning'), 'コインランドリー': ('サービス', 'shop', 'laundry'), 'マッサージ・整体': ('サービス', 'shop', 'massage'), '鍼灸・接骨院など': ('医療', 'healthcare', 'alternative'),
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
    find = ''.join(f'  nwr["{k}"~"^({"|".join(v)})$"](area.a);\n' for k, v in tag.items()) + more if kinds else '  nwr["shop"](area.a);\n  nwr["amenity"~"^(' + '|'.join(v for g, k, v in OSM.values() if k == 'amenity' and g not in ('交通', '公共', '遊び・観光')) + ')$"](area.a);\n  nwr["healthcare"="alternative"](area.a);\n'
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
    return [(n, disk_read(n)) for n in disk_names() if word.lower() in n.lower() and n.lower().endswith(('.zip', '.csv', '.txt', '.geojson'))]


def disk_names():
    """data フォルダの中のファイルの名前"""
    d = os.path.join(os.path.dirname(os.path.abspath(__file__)), DATA_DIR or 'data')
    return sorted(n for n in os.listdir(d) if not n.startswith('.') and os.path.isfile(os.path.join(d, n))) if DATA_DIR and os.path.isdir(d) else []


def disk_read(n):
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), DATA_DIR, n), 'rb') as f:
        return f.read()


def disk_kind(n):
    """置いてあるファイルの使い道（名前で見分ける）"""
    u = n.upper()
    if m := re.search(r'T00\d{4}', u):
        return {'T001141': '人口', 'T001162': '従業者数'}.get(m[0], 'その他のメッシュ統計')
    return '駅' if re.match('S12', u) else 'バス停' if re.match('P11', u) else '開けるデータ' if u.endswith(('.CSV', '.XLSX', '.GEOJSON', '.JSON', '.ZIP', '.GPKG')) else ''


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


_E = 'https://www.e-stat.go.jp/gis/statmap-search?page=1&type=1&aggregateUnit=H&datum=2011'
PAGE_POP = _E + '&toukeiCode=00200521&toukeiYear=2020&serveyId=H002005112020&statsId=T001141'
PAGE_WORK = _E + '&toukeiCode=00200553&toukeiYear=2021&serveyId=H002005112021&statsId=T001162'


def pop_codes(la, lo):
    """今の表がかかる、1次メッシュ（約80km四方）の番号"""
    ok = np.isfinite(la) & np.isfinite(lo)
    p = .012   # 端のとなりのメッシュも入るように、少し広げる
    i, j = mesh_index(np.r_[la[ok] - p, la[ok] - p, la[ok] + p, la[ok] + p], np.r_[lo[ok] - p, lo[ok] + p, lo[ok] - p, lo[ok] + p], 4)
    return sorted(set(index_to_code(i, j, 4)))


def load_pop(codes):
    """今の表のある場所の、人口と従業者数など（500mメッシュ）を読む。置いてあるファイルを先に使い、足りない区画だけネットから取る"""
    if len(codes) > 9:
        raise ValueError(f'データの範囲が広すぎます（約80km四方の区画が{len(codes)}個）。9個までにしてください')
    note = []

    def part(word, url, label):
        T, f = [], on_disk(word)
        if f:
            t, level = read_stats(f)
            if level == 9:
                T.append(t[t['メッシュコード'].str[:4].isin(codes)])
            else:
                note.append(f'{label}: 置いてあるファイルは500mメッシュではないので、使っていません。')
        have = set(T[0]['メッシュコード'].str[:4]) if T else set()
        got, bad = [], []
        for c in [c for c in codes if c not in have] if url else []:
            try:
                raw = fetch(url.format(code=c))
                got.append((f'{c}.zip' if raw[:2] == b'PK' else f'{c}.txt', raw))
            except Exception as e:
                bad.append((c, e))   # 海だけの区画には、ファイルが無いことがある
        if got:
            T.append(read_stats(got)[0])
        if not T or not sum(map(len, T)):
            raise ValueError(bad[0][1] if bad else '今の表の場所のデータがありません')
        if bad:
            note.append(f'{label}のファイルが取れなかった区画: {"、".join(c for c, _ in bad)}（海だけの区画なら、問題ありません）')
        return pd.concat(T, ignore_index=True).drop_duplicates('メッシュコード')

    out, src = part('T001141', URL_POP, '人口'), ['国勢調査 2020年']
    try:
        w = part('T001162', URL_WORK, '従業者数')
        # 産業ごとの列はとても多いので、全産業の合計だけを使う
        a = [c for c in w if '全産業' in str(c)]
        a = [c for c in a if not re.search('男|女', str(c))] or a or [c for c in w if c != 'メッシュコード']
        out = out.merge(w[['メッシュコード', *a]], on='メッシュコード', how='outer', suffixes=('', '（従業者の表）'))
        src.append('経済センサス‐活動調査 2021年')
    except Exception as e:
        note.append(f'従業者数は読み込めなかったので、人口だけを使います（{e}）。')
    for k in sorted({re.search(r'T00\d{4}', n.upper())[0] for n in disk_names() if disk_kind(n) == 'その他のメッシュ統計'}):
        try:
            out = out.merge(part(k, '', k), on='メッシュコード', how='left', suffixes=('', f'（{k}）'))
            src.append(k)
        except Exception as e:
            note.append(f'{k}は使っていません（{e}）。')
    S.pre_note = ['出典: ' + '、'.join(src) + '（e-Stat）を加工', *note]
    return out.reset_index(drop=True), 9


def pop_source(la, lo, key):
    """人口などのメッシュ統計を用意する → 表・桁数"""
    if st.checkbox('サンプルの人口を使う（架空）', value=S.name.startswith('サンプル'), key=f'{key}:s'):
        return sample_stats()
    if st.radio('人口のデータ', ['自動で読み込む（人口と従業者数）', 'ファイルを選ぶ'], horizontal=True, key=f'{key}:src').startswith('自動'):
        codes = pop_codes(la, lo)
        if not set(codes) <= set(S.get('pre_pop_id') or []):
            need(st.button('この場所の人口を読み込む', type='primary', key=f'{key}:go'), 'ボタンを押すと、今の表がある場所の人口（2020年）と従業者数（2021年）を、500mメッシュで読み込みます')
            try:
                S.pre_pop, S.pre_pop_id = load_pop(codes), codes
            except Exception as e:
                fail(e, PAGE_POP, 'T001141')
            st.rerun()   # 読み込みのボタンを消して、結果を出す
        for c in S.get('pre_note', []):
            st.caption(c)
        return S.pre_pop
    with st.expander('e-Stat からのダウンロード方法（無料）'):
        st.markdown('''1. ページを開く: [人口（国勢調査2020年）](''' + PAGE_POP + ''')・[従業者数（経済センサス2021年）](''' + PAGE_WORK + ''')
2. 「地域」の番号を探して、「CSV」を押す（今の表の場所は ''' + '、'.join('M' + c for c in pop_codes(la, lo)[:9]) + '''）
3. zipのまま、下で選ぶ。人口と従業者数を、いっしょに選んでもよい

どちらも「500mメッシュ」「JGD2011」の表です。「境界データ」は選びません。''')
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


# ---------- 地図と表に出す名前（駅・市区町村・町） ----------
def cities():
    """全国の市区町村の、真ん中と範囲"""
    if 'city_t' not in S:
        p = zlib.decompress(base64.b85decode(CITY_Z)).decode().split('|')
        pref = [n for w in p[0].split(',') for n in [w.split(':')[0]] * int(w.split(':')[1])]
        y, x, a, b, c, e = [np.array(v.split(','), int) / 200 for v in p[2:]]
        t = pd.DataFrame({'pref': pref, 'city': p[1].split(','), 'y': y, 'x': x, 'y0': y - a, 'y1': y + b, 'x0': x - c, 'x1': x + e})
        # 元のデータに無い2つの町村を足す
        add = pd.DataFrame([['東京都', '利島村', 34.523, 139.279, 34.51, 34.533, 139.267, 139.294], ['熊本県', '球磨郡湯前町', 32.272, 131.012, 32.229, 32.32, 130.963, 131.055]], columns=t.columns)
        S.city_t = pd.concat([t, add], ignore_index=True)
    return S.city_t


@st.cache_data(ttl=7 * 24 * 3600, max_entries=10, show_spinner='町名を読み込んでいます…')
def towns(names):
    """市区町村 [(県, 市区町村)] の町名と位置"""
    def one(n):
        q = urllib.request.Request(URL_TOWN.format(pref=quote(n[0]), city=quote(n[1])), headers={'User-Agent': 'streamlit-gis-app'})
        with urllib.request.urlopen(q, timeout=20) as f:
            return [(n[1], t['town'], t['lat'], t['lng']) for t in json.loads(f.read()) if t.get('lat') and t.get('lng')]
    with ThreadPoolExecutor(6) as ex:
        got = [t for v in ex.map(one, names) for t in v]
    if not got:
        raise ValueError('町名がありません')
    return pd.DataFrame(got, columns=['city', 'town', 'y', 'x'])


def soft(kind, make):
    """名前が取れなくても、地図や表は出す。失敗したら5分は取りに行かない"""
    if time.time() - S.get(f'miss_{kind}', 0) < 300:
        return None
    try:
        return make()
    except Exception as e:
        S[f'miss_{kind}'] = time.time()
        st.caption(f'{kind}を読み込めませんでした（{e}）。5分後に、もう一度試します。')
        return None


def near_towns(y0, y1, x0, x1):
    c = cities()
    c = c[(c['y1'] > y0 - .01) & (c['y0'] < y1 + .01) & (c['x1'] > x0 - .01) & (c['x0'] < x1 + .01)]
    if not URL_TOWN or c.empty:
        return None
    if len(c) > 60:
        st.caption(f'範囲に市区町村が{len(c)}個あるので、町名は出しません（60個まで）。')
        return None
    return soft('町名', lambda: towns(tuple(zip(c['pref'], c['city']))))


def stations():
    """駅名と乗降客数（もう読み込んであれば、それを使う）"""
    if 'pre_eki' in S:
        return S.pre_eki

    def make():
        f = on_disk('S12') or [('S12.zip', fetch(URL_STATION))]
        S.pre_eki = one_station(read_any(f[-1][1], f[-1][0])[0])
        return S.pre_eki
    return soft('駅名', make)


def eki(n):
    return n.astype(str).where(n.astype(str).str.endswith('駅'), n.astype(str) + '駅')


def with_place(t, y, x):
    """表に「場所」（市区町村と町名）と「近い駅」の列を足す"""
    y, x = np.asarray(y, float), np.asarray(x, float)
    if not len(t) or not NAMES:
        return t
    new = {}
    if {'市区町村名', '町名'} & set(NAMES):
        w = near_towns(y.min(), y.max(), x.min(), x.max())
        if w is not None:
            k = tree(w['y'], w['x']).query(np.radians(np.c_[y, x]))
            far, at = k[0][:, 0] * R, k[1][:, 0]
            new['場所'] = np.where(far < 3000, (w['city'] + ' ' + w['town']).to_numpy(object)[at], '')
    if '駅名' in NAMES:
        e = stations()
        if e is not None and len(e):
            k = tree(e['緯度'], e['経度']).query(np.radians(np.c_[y, x]))
            far, at = k[0][:, 0] * R, k[1][:, 0]
            n = eki(e['駅名']).to_numpy(object)[at]
            new['近い駅'] = [f'{a}（{b:,.0f}m）' if b < 1000 else f'{a}（{b / 1000:,.1f}km）' for a, b in zip(n, far)]
    at = 1 if t.columns[0] in ('メッシュコード', 'かたまり') else 0
    return pd.concat([t.iloc[:, :at], pd.DataFrame(new, index=t.index), t.iloc[:, at:]], axis=1) if new else t


def name_layers(view, height, own=None):
    """地図に重ねる名前。利用者の多い駅 → 市区町村 → 町の順に置き、重なるときは少しずらす"""
    if own is None and not NAMES:
        return []
    ppd = 512 * 2 ** view.zoom / 360   # 経度1度の長さ（画面の点の数）
    k = np.cos(np.radians(view.latitude))
    dx, dy = 650 / ppd, (height / 2 + 150) / ppd * k
    y0, y1, x0, x1 = view.latitude - dy, view.latitude + dy, view.longitude - dx, view.longitude + dx
    P, rad = [], {}
    if own is not None:   # 地域マップの名前（文字, 緯度, 経度, 丸の半径）
        P = [(t, a, b, 3) for t, a, b, _ in own if y0 < a < y1 and x0 < b < x1]
        rad = {(a, b): z for _, a, b, z in own}
    if own is None and '市区町村名' in NAMES:
        c = cities()
        c = c[c['y'].between(y0, y1) & c['x'].between(x0, x1)]
        P += [(re.sub('^.+?郡(?=.+[町村]$)', '', n), a, b, 0) for n, a, b in zip(c['city'], c['y'], c['x'])]
    if own is None and '駅名' in NAMES:
        e = stations()
        if e is not None:
            v = next(c for c in e if str(c).startswith('乗降客数'))
            e = e[e['緯度'].between(y0, y1) & e['経度'].between(x0, x1)].sort_values(v, ascending=False)
            P += [(n, a, b, 1) for n, a, b in zip(eki(e['駅名']), e['緯度'], e['経度'])]
    if own is None and '町名' in NAMES and view.zoom > 9:
        w = near_towns(max(y0, 20), y1, x0, x1)
        if w is not None:
            w = w.assign(town=w['town'].str.replace('[一二三四五六七八九十〇]+丁目$', '', regex=True)).groupby(['city', 'town'], as_index=False)[['y', 'x']].mean()   # 丁目はまとめて1つの名前にする
            w = w[w['y'].between(y0, y1) & w['x'].between(x0, x1)]
            P += [(n, a, b, 2) for n, a, b in zip(w['town'], w['y'], w['x'])]
    P = [p for j, top in ((3, 300), (1, 300), (0, 200), (2, 300)) for p in [p for p in P if p[3] == j][:top]]   # 駅を一番先に。多すぎると重くなるので、数に上限を付ける
    Q = {'少なめ': -.3, 'ふつう': 0, '多め': 1.5}[NAME_N]
    MOVE = {0: [(0, 0), (0, -20), (0, 20), (0, -38), (0, 38)], 2: [(0, 0), (0, -12), (0, 12)]}
    kept, out = [], []   # kept: 置いた名前（経度, 緯度, ずらす量, 半分の幅, 出始める拡大率）

    def free(a, b, ox, oy, w, up):
        q = ppd * 2 ** up
        return not any(z <= up and abs((b - p) * q + ox - ex) < w + g and abs((o - a) * q + oy - ey) < 18 for p, o, ex, ey, g, z in kept)

    tall = lambda v: float(np.degrees(np.arctanh(np.sin(np.radians(v)))))   # 緯度 → 地図の上での縦の位置
    for n, a, b, kind in P:
        my = tall(a)
        w = sum(3.6 if c.isascii() else 6.5 for c in n) + 4
        z = rad.get((a, b), 0)
        at = ([(0, 0), (0, -9), (0, 9)] if z > 13 else [(0, -z - 10), (0, z + 10), (w + z + 2, 0), (-w - z - 2, 0)]) if kind == 3 else MOVE.get(kind) or [(0, -16), (0, 16), (w + 7, 0), (-w - 7, 0)]
        # 今の広さで置けなければ、置ける所まで拡大してみる
        steps = [Q] if NAME_N == '少なめ' else np.arange(Q, max(Q, 17 - view.zoom) + .5, .5)
        hit = next(((float(up), m) for up in steps for m in at if free(my, b, *m, w, up)), None)
        if hit:
            up, (ox, oy) = hit
            kept.append((b, my, ox, oy, w, up))
            size = (15, 13, 12, 13)[kind]
            # 大きさをメートルで決めると、引いたときは小さく、拡大すると大きくなる
            far = max(up, 0) if up > Q else 0
            out.append((n, a, b, kind, [ox, oy], size * 78271.5 * k / 2 ** (view.zoom + far) if far else 1e6))
    L = []
    for kind, (color, size) in enumerate([([20, 50, 100], 15), ([170, 30, 25], 13), ([60, 70, 80], 12), ([25, 30, 40], 13)]):
        d = pd.DataFrame([(n, a, b, o, m) for n, a, b, j, o, m in out if j == kind], columns=['t', 'la', 'lo', 'o', 'm'])
        if len(d):
            L.append(pdk.Layer('TextLayer', d, get_position='[lo, la]', get_text='t', get_size='m', size_units=pdk.types.String('meters'), size_max_pixels=size, get_color=color,
                               background=True, get_background_color=[255, 255, 255, 140 if kind == 3 else 205], get_pixel_offset='o', character_set=pdk.types.String('auto')))   # auto が無いと、漢字が消える
    return L


def draw(layers, la, lo, height=480, own=None, pad=1):
    la, lo = np.asarray(la)[np.isfinite(la)], np.asarray(lo)[np.isfinite(lo)]
    a, b, c, d = np.quantile(la, .01), np.quantile(la, .99), np.quantile(lo, .01), np.quantile(lo, .99)
    span = max((b - a) * 1.3 * 480 / max(height, 480), (d - c) * pad, .003)
    view = pdk.ViewState(latitude=float((a + b) / 2), longitude=float((c + d) / 2), zoom=float(np.clip(np.log2(230 / span), 3, 16)))
    layers = list(layers) + name_layers(view, height, own)
    st.pydeck_chart(pdk.Deck(layers, initial_view_state=view, map_style=map_style(BG), tooltip={'text': '{tip}'}), height=height)
    if BG in GSI:
        st.caption('背景: [地理院タイル](https://maps.gsi.go.jp/development/ichiran.html)（国土地理院）に、データを重ねて表示' + ('　名前: ' + '、'.join(dict.fromkeys({'駅名': '国土数値情報（駅別乗降客数）'}.get(n, '[Geolonia 住所データ](https://github.com/geolonia/japanese-addresses)（CC BY 4.0）') for n in (NAMES if own is None else ['市区町村名']))) if NAMES or own is not None else ''))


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
    out = with_place(t.drop(columns=['_i', '_j']), y, x)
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


def rank_corr(x, y, z=None):
    """順位どうしの相関（スピアマン）。z があれば、z の影響を引いたあとの相関"""
    a, b = [pd.Series(np.asarray(v, float)).rank().to_numpy() for v in (x, y)]
    if z is not None:
        c = np.c_[np.ones(len(a)), pd.Series(np.asarray(z, float)).rank().to_numpy()]
        a, b = [v - c @ np.linalg.lstsq(c, v, rcond=None)[0] for v in (a, b)]
    return float(np.corrcoef(a, b)[0, 1]) if a.std() > 1e-6 and b.std() > 1e-6 else np.nan


def page_link(q, stats, kinds, place):
    """メッシュごとの 統計（人口・従業者数など）と店の数の関係。q: 1メッシュ1行の表"""
    st.subheader('2つの数の関係')
    st.caption('「働く人が多い所ほど、マッサージ店も多い？」のような問いを、メッシュごとの数で確かめます。')
    a, b = st.columns(2)
    X = a.selectbox('横（くらべる数）', stats, key='ln:x' + '|'.join(stats)[:200])
    Y = b.selectbox('縦（店の数）', list(kinds), key='ln:y' + '|'.join(kinds)[:200])
    d = pd.DataFrame({'x': q[X].astype(float), 'y': kinds[Y], 'z': kinds['全部の店'] - kinds[Y] if Y != '全部の店' else 0}).join(place).dropna(subset=['x'])
    if len(d) < 10 or d['x'].nunique() < 3 or d['y'].nunique() < 2:
        st.info(f'関係を調べるには、メッシュか店の数が足りません（メッシュ{len(d)}個、店{int(d["y"].sum())}店）。広い範囲のデータを使うか、ほかの業種を選んでください。')
        return
    word = lambda v: 'ほとんど関係が見えません' if abs(v) < .2 else f'{"弱い" if abs(v) < .4 else "中くらいの" if abs(v) < .7 else "強い"}関係があります（{X}が多い所ほど、{"多い" if v > 0 else "少ない"}）'
    rho = rank_corr(d['x'], d['y'])
    e = 1.96 / max(len(d) - 3, 1) ** .5
    lo_, hi_ = np.tanh(np.arctanh(np.clip(rho, -.999, .999)) + np.array([-e, e]))
    t = [f'**{X}と{Y}の数**: {word(rho)}。相関は {rho:.2f}（目安の幅 {lo_:.2f}〜{hi_:.2f}）です。']
    if lo_ < 0 < hi_ and abs(rho) >= .2:
        t.append('ただし、メッシュが少なく、たまたまの可能性が残ります。')
    if Y != '全部の店' and d['z'].nunique() > 2:
        k = rank_corr(d['x'], d['y'], d['z'])
        if k == k:
            t.append(f'**ほかの店の多さをそろえると**: 相関は {k:.2f} です。' + ('関係はほとんど消えます。店が集まる街だから多いだけ、と考えられます。' if abs(k) < .2 <= abs(rho) else '関係はまだ残っています。ただ、にぎやかさを完全にはそろえられないので、決め手にはなりません。' if abs(k) >= .2 and k * rho > 0 else '街のにぎやかさを除いても、はっきりした関係は見えません。' if abs(k) < .2 else 'にぎやかさをそろえると、向きが変わります。くわしく見る必要があります。'))
    if d['y'].sum() < 30:
        t.append(f'{Y}は{int(d["y"].sum())}店だけなので、結果は大きくぶれます。')
    st.info('\n\n'.join(t))
    d = d.rename(columns={'x': X, 'y': '店の数_'})
    c = alt.Chart(d.drop(columns='z')).mark_circle(size=60, opacity=.45, color=BLUE).encode(
        x=alt.X('x_:Q', title=X, scale=alt.Scale(type='sqrt')), y=alt.Y('店の数_:Q', title=f'{Y}の数（1メッシュ）', scale=alt.Scale(type='sqrt'), axis=alt.Axis(tickMinStep=1, format='d')),
        tooltip=[alt.Tooltip(f'{p}:N') for p in place] + [alt.Tooltip('x_:Q', title=X, format=',.0f'), alt.Tooltip('店の数_:Q', title=Y)]).transform_calculate(x_=f'datum[{json.dumps(X, ensure_ascii=False)}]')
    chart(c, 340)
    st.caption('点1つが、メッシュ1つです（周りのメッシュは足していません）。どちらの目もりも、小さい方を広げています。')
    # 横の数で4つに分ける
    g = pd.qcut(d[X].rank(method='first'), 4, labels=['少ない', 'やや少ない', 'やや多い', '多い'])
    v = d.groupby(g, observed=True)
    out = pd.DataFrame({f'{X}の幅': [f'{short(m)}〜{short(n)}' for m, n in zip(v[X].min(), v[X].max())], 'メッシュ': v.size().to_numpy(), f'{Y}の合計': v['店の数_'].sum().astype(int).to_numpy(), '1メッシュの平均': v['店の数_'].mean().round(2).to_numpy(),
                        '1店以上ある割合(%)': (v['店の数_'].agg(lambda s: (s > 0).mean()) * 100).round(0).astype(int).to_numpy()}, index=pd.Index(['少ない', 'やや少ない', 'やや多い', '多い'], name=X)).reset_index()
    show(out, hide_index=True)
    st.caption('これは場所どうしの関係です。関係があっても、原因とは限りません。たとえばマッサージ店が多くても、「そこで働く人の仕事が大変」とは言えません。')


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
    out = with_place(q.drop(columns=['_i', '_j']), cy, cx)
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
    st.divider()
    # 種類ごとの店の数（そのメッシュの中だけ）
    seen = ok
    each = {'全部の店': None}
    if kind:
        shop = A & ~ks.isin(['駅', 'バス停']).fillna(False).to_numpy(bool)   # 上で種類をしぼっていても、「ほかの店」は全部の店で数える
        top = ks[shop].value_counts()
        for k in list(dict.fromkeys([*(use or []), *top.index])):
            if k in top.index and k:
                each[k] = shop & (ks == k).fillna(False).to_numpy(bool)
        seen = shop
    each['全部の店'] = seen
    ij = pd.MultiIndex.from_arrays([q['_i'], q['_j']])

    class Count(dict):   # 選ばれた種類だけを数える（種類が多いと時間がかかるため）
        def __getitem__(self, k):
            w = each[k]
            a_, b_ = mesh_index(la[w], lo[w], level)
            return pd.Series(1, index=pd.MultiIndex.from_arrays([a_, b_])).groupby(level=[0, 1]).sum().reindex(ij).fillna(0).to_numpy(int)
    order = ([*(use or [])] + ['全部の店'] if kind and use else ['全部の店']) + [k for k in each if k != '全部の店' and k not in (use or [] if kind else [])]
    sts = [v] + [c for c in num if c != v]
    more = pd.DataFrame({'_i': i, '_j': j, **{c: t[c].to_numpy() for c in sts}})[i >= 0].drop_duplicates(['_i', '_j']).set_index(['_i', '_j']).reindex(ij).reset_index(drop=True)
    page_link(more, sts, Count({k: 0 for k in order}), out[[c for c in ('場所', '近い駅', 'メッシュコード') if c in out]].reset_index(drop=True))
    st.divider()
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
        named = with_place(t, cy, cx)
        draw([mesh_layer(i, j, 8, col, tips(named.fillna('-'), list(named.columns)))], cy, cx)
        legend(leg, val)
        st.caption('昼と夜の比が1より大きい所は、昼に人が集まる街（オフィス・商業）。1より小さい所は、住宅地です。')
        show(named.sort_values(val, ascending=False), hide_index=True)
        download(named, 'people_1km.csv')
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
    f = with_place(m[q].reset_index(drop=True), y[q], x[q])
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
def near_compare(kind, d0, y, x, T, rs, what):
    """業種ごとに、相手（駅など）までの近さを比べる。その範囲の土地全体とも比べて、かたよりを見る"""
    import shapely
    st.subheader('業種ごとの近さの比較')
    st.caption(f'「{what}の周辺だけにある？」「ほかの店より{what}に近い？」を確かめます。')
    n = kind.value_counts()
    # 店を結んだ範囲の中に、等間隔の点を約1万個置いて「土地全体」の代わりにする
    hull = shapely.convex_hull(shapely.multipoints(np.c_[x, y]))
    land = np.array([])
    if hull.geom_type == 'Polygon' and len(y) >= 10:
        a, b, c, d = hull.bounds
        k = np.cos(np.radians((b + d) / 2))
        step = max(((c - a) * k * (d - b) / 20000) ** .5, 1e-6)
        gx, gy = [v.ravel() for v in np.meshgrid(np.arange(a, c, step / k), np.arange(b, d, step))]
        w = shapely.contains_xy(hull, gx, gy)
        if w.sum() >= 100:
            land = T.query(np.radians(np.c_[gy[w], gx[w]]), k=1)[0][:, 0] * R
    a, b = st.columns(2)
    me = a.selectbox('調べる業種', list(n.index), format_func=lambda v: f'{v}（{n[v]:,}）', key=f'nc:me{S.get("load_no", 0)}')
    lim = b.selectbox('「近く」とみなす距離', rs, format_func=lambda v: f'{v:g}m以内', key='nc:r')
    A, B = d0[kind == me], d0[kind != me]
    p, z = (A <= lim).mean(), (land <= lim).mean() if len(land) else np.nan
    t = [f'{me} {len(A):,}店のうち、{what}から{lim:g}m以内は **{p:.0%}**（{int((A <= lim).sum()):,}店）です。']
    if p == 1:
        t.append(f'このデータでは、全部が{what}の近くにあります。')
    elif p >= .95:
        t.append(f'ほとんどが{what}の近くですが、離れた店も{int((A > lim).sum())}店あります。')
    else:
        t.append(f'{int((A > lim).sum()):,}店は{lim:g}mより遠いので、「{what}の周辺だけ」とは言えません。')
    if z == z:
        t.append(f'土地全体では、{lim:g}m以内は{z:.0%}です。' + (f'{me}は、場所をでたらめに選んだときの約{p / z:.1f}倍、{what}の近くにあります。' if z > 0 and p > z * 1.2 and p - 1.96 * (p * (1 - p) / len(A)) ** .5 - .5 / len(A) > z else f'{me}が{what}の近くに集まっているとは言えません。' if z > 0 else ''))
        if z > .8:
            t.append('ただし、土地のほとんどが「近く」に入っています。距離を小さくしないと、差が見えません。')
    if len(B):
        q = (B <= lim).mean()
        gap = 1.96 * (p * (1 - p) / len(A) + q * (1 - q) / len(B) + (.25 / len(A) ** 2 + .25 / len(B) ** 2)) ** .5
        t.append(f'ほかの業種は{q:.0%}です。' + (f'{me}のほうが{what}の近くに{"多い" if p > q else "少ない"}と言えそうです。' if abs(p - q) > gap else '差は小さいか、店の数が足りないので、はっきりした違いとは言えません。'))
    if len(A) < 20:
        t.append(f'{me}は{len(A)}店しか無いので、割合は大きくぶれます。')
    st.info('\n\n'.join(t))
    # 距離ごとの割合の線
    show_ = [me] + [v for v in n.index if v != me and n[v] >= 5][:4]
    end = float(max(np.quantile(d0, .95), max(rs)))
    g = np.linspace(0, end, 41)
    L = [(f'{v}', d0[kind == v]) for v in show_] + ([('土地全体', land)] if len(land) else [])
    c = pd.DataFrame([(k, u, float((np.asarray(v) <= u).mean() * 100)) for k, v in L for u in g], columns=['業種', '距離(m)', '割合(%)'])
    hexa = lambda q: '#%02x%02x%02x' % tuple(q)
    names = [k for k, _ in L]
    cl = [hexa(PAL[i % 8]) for i in range(len(show_))] + ['#888888'] * bool(len(land))
    base = alt.Chart(c).encode(x=alt.X('距離(m):Q', title=f'{what}までの距離（m）', scale=alt.Scale(domain=[0, end], nice=False)), y=alt.Y('割合(%):Q', title='この距離までに入る割合（%）', scale=alt.Scale(domain=[0, 100])),
                               color=alt.Color('業種:N', sort=names, scale=alt.Scale(domain=names, range=cl), legend=alt.Legend(orient='bottom', title=None)), tooltip=['業種', alt.Tooltip('距離(m):Q', format=',.0f'), alt.Tooltip('割合(%):Q', format='.0f')])
    ln = base.transform_filter(alt.datum['業種'] != '土地全体').mark_line(strokeWidth=2) + base.transform_filter(alt.datum['業種'] == me).mark_line(strokeWidth=4)
    chart(ln + base.transform_filter(alt.datum['業種'] == '土地全体').mark_line(strokeWidth=2, strokeDash=[5, 4]) if len(land) else ln, 340)
    st.caption(f'線が左上にあるほど、{what}の近くに集まっています。灰色の点線は、店の範囲の土地全体です。')
    rows = [(v, len(q), round(float(np.median(q))), *[round(float((np.asarray(q) <= u).mean() * 100), 1) for u in rs], round(float(np.max(q)))) for v, q in [(v, d0[kind == v]) for v in n.index] + ([('（土地全体）', land)] if len(land) else [])]
    t = pd.DataFrame(rows, columns=['業種', '店の数', '距離の真ん中の値(m)', *[f'{u:g}m以内(%)' for u in rs], '一番遠い(m)'])
    t['店の数'] = t['店の数'].astype('Int64').where(t['業種'] != '（土地全体）')
    t = t.sort_values('距離の真ん中の値(m)', kind='stable').reset_index(drop=True)
    show(t, hide_index=True)
    download(t, 'near_by_kind.csv', '業種ごとの表をCSVで保存')
    st.caption('店を結んだ範囲で比べるので、集めた範囲が変わると「土地全体」の割合も変わります。範囲の外の駅が相手に入っていないと、端の店は遠めに出ます。')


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
    rs = numbers(st.text_input('数える範囲（m、カンマ区切り）', '300, 500, 1000'))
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
    ks = df[kc].astype('string').str.strip() if kc else pd.Series('全部の店', index=df.index, dtype='string')
    use = ok & ks.notna().to_numpy(bool) & ~ks.isin(['', '駅', 'バス停']).fillna(True).to_numpy(bool)   # 駅・バス停は店ではないので比べない
    if use.sum() >= 5:
        st.divider()
        what = pre if own is not None else '駅' if '駅' in ''.join(map(str, d2.columns)) or any(str(c).startswith('S12_') for c in d2) or d2[name].astype(str).str.contains('駅').mean() > .5 else 'バス停' if 'バス停' in ''.join(map(str, d2.columns)) else pre
        near_compare(ks[use].astype(str).reset_index(drop=True), d0[use].astype(float).reset_index(drop=True), la[use], lo[use], T, rs, what)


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
    word = lambda c: bool(re.search('業種|種類|分類|業態|ジャンル|カテゴリ|category|^type$|^kind$', str(c), re.I))
    text = [c for c in df if not pt.is_numeric_dtype(df[c]) and not is_date_like(df[c]) and 2 <= df[c].nunique() <= (500 if word(c) else MAX_CATS)]
    text.sort(key=lambda c: next((i for i, w in enumerate(('業種', '種類')) if str(c) == w), 2 if word(c) else 3))
    kind, use, apart = None, [], False
    if text:
        kind = st.selectbox('業種の列', ['（使わない）'] + text, index=1 if word(text[0]) else 0, key=f'dense:c{S.get("load_no", 0)}')
        kind = kind if kind in df else None
    if kind:
        K = df[kind].astype('string').str.strip()
        cnt = K[np.isfinite(la) & np.isfinite(lo)].value_counts()
        cnt = cnt[cnt.index != '']
        use = st.multiselect(f'かたまりを作る{kind}（空なら全部）', list(cnt.index), format_func=lambda v: f'{v}（{cnt.get(v, 0):,}）', key=f'dense:v{kind}{S.get("load_no", 0)}')
        if len(use) != 1:
            apart = st.radio('作り方', ['まとめて', '別々に'], format_func=lambda v: {'まとめて': '選んだものをまとめて', '別々に': f'{kind}ごとに別々に'}[v], horizontal=True, key='dense:how',
                             help='まとめて: ちがう業種の店も、近ければ1つのかたまりになります。別々に: 「カフェ1」「カフェ2」のように、業種ごとに作ります') == '別々に'
    st.caption('近くに固まっている点を見つけて、かたまりごとに番号を付けます（DBSCAN）。')
    a, b = st.columns(2)
    r = a.number_input('となりとみなす距離（m）', 10, 50000, 300, 50)
    n = b.number_input('かたまりとみなす最少の数', 2, 1000, 5 if use or apart else 10, key=f'dense:n{bool(use or apart)}')
    on = np.isfinite(la) & np.isfinite(lo)
    if use:
        on &= K.isin(use).fillna(False).to_numpy(bool)
    need(on.sum() <= 50000, 'この処理は5万件までです。前もって件数をしぼってください')
    need(on.any(), '使える行がありません。')
    big = lambda ok: pd.Series(DBSCAN(eps=r / R, min_samples=int(n), metric='haversine', algorithm='ball_tree').fit_predict(np.radians(np.c_[la[ok], lo[ok]])), index=ok)
    order = lambda q: {c: i + 1 for i, c in enumerate(q[q >= 0].value_counts().index)}   # 大きい順に 1, 2, 3 …
    if apart:
        g = pd.Series(pd.NA, index=df.index, dtype='string')
        who = [v for v in cnt.index if v in use or not use]
        for v in who:
            ok = np.flatnonzero(on & (K == v).fillna(False).to_numpy(bool))
            q = big(ok)
            m = order(q)
            g.iloc[ok] = [f'{v}{" " if v[-1:].isdigit() else ""}{m[c]}' if c in m else 'ばらばら' for c in q]
        inside = (g.notna() & (g != 'ばらばら')).to_numpy(bool)
        tone = {v: PAL[i % 8] for i, v in enumerate(who)}
        col = [tone[k] if z else [190, 190, 190] for k, z in zip(K[on], inside[on])]
    else:
        ok = np.flatnonzero(on)
        q = big(ok)
        m = order(q)
        g = pd.Series(pd.NA, index=df.index, dtype='Int64')
        g.iloc[ok] = [m.get(c, 0) for c in q]
        inside = (g > 0).fillna(False).to_numpy(bool)
        col = [PAL[(int(x) - 1) % 8] if x > 0 else [190, 190, 190] for x in g[on]]
    metrics([('かたまりの数', g[inside].nunique()), ('かたまりに入った行', f'{int(inside.sum()):,}'), ('ばらばらの行', f'{int((on & ~inside).sum()):,}')])
    if not inside.any():
        st.warning('かたまりが見つかりません。距離を大きくするか、最少の数を小さくしてください。業種をしぼると店が減るので、最少の数も小さめ（3〜5）が向いています。')
    name = next((c for c in df if str(c) in ('店名', '名前', '名称', '施設名')), None)
    lines = [f'かたまり: {x}' if z else 'ばらばら' for x, z in zip(g[on], inside[on])]
    for c in (kind, name):
        if c:
            lines = [f'{t}\n{c}: {"-" if pd.isna(v) else v}' for t, v in zip(lines, df[c][on])]
    z = inside[on]   # 灰色の点を先に描いて、かたまりの点を上に出す
    part = lambda w: points(la[on][w], lo[on][w], [c for c, k in zip(col, w) if k], [t for t, k in zip(lines, w) if k])
    draw([part(w) for w in (~z, z) if w.any()], la[on], lo[on])
    if apart:
        legend([(tone[v], v) for v in who if inside[(K == v).fillna(False).to_numpy(bool)].any()][:12] + [([190, 190, 190], 'ばらばら')], kind)
        none = [v for v in who if not inside[(K == v).fillna(False).to_numpy(bool)].any()]
        if none and inside.any():
            st.caption(f'かたまりが無かった{kind}: {"、".join(none[:10])}{f" など{len(none)}種類" if len(none) > 10 else ""}')
    if inside.any():
        d = df.assign(かたまり=g, _a=la, _o=lo)[inside]
        k = d.groupby('かたまり')
        t = pd.DataFrame({'件数': k.size(), '中心の緯度': k['_a'].mean().round(6), '中心の経度': k['_o'].mean().round(6)})
        if apart:
            t.insert(0, kind if kind != '件数' else '業種', K[inside].groupby(g[inside]).first())
        elif kind and len(use) != 1:   # 例: カフェ 12・スーパー 5
            t.insert(1, '内訳', K[inside].fillna('（空）').groupby(g[inside]).agg(lambda x: '・'.join(f'{a} {b}' for a, b in x.value_counts().head(5).items()) + (' ほか' if x.nunique() > 5 else '')))
        for c in [c for c in cols_of(df)[0] if c not in ('緯度', '経度')][:4]:
            t[f'{c}（平均）'] = k[c].mean().round(2)
        t = t.sort_values('件数', ascending=False, kind='stable') if apart else t
        t = with_place(t.reset_index(), t['中心の緯度'], t['中心の経度'])
        show(t, hide_index=True)
        download(t, 'clusters.csv', 'かたまりの表をCSVで保存')
        st.caption('かたまりが1つにつながりすぎるときは、距離を小さくしてください。' + ('' if apart and len(who) <= 8 else '色は8色をくり返しています。'))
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
| コンビニは駅の周りだけ？ | 近くの施設（業種ごとの近さの比較） |
| 働く人が多い所ほど、この店も多い？ | 人口と店（2つの数の関係） |
| この店の1km以内は？ | 商圏 |
| 市区町村別に数えたい | 区域ごと |
| どこに固まっている？ | 密集エリア |
| 県や市ごとの数値を、丸や塗り分けで出したい | 地域マップ |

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

**よく使うデータを置いておく**: アプリのファイルと同じ場所に「data」フォルダを作り、ファイルを入れます。店などのデータは「データを選ぶ」の一覧に出ます。人口・従業者数・駅・バス停は、名前を変えずに入れると自動で使います

**どこの場所か分かりにくい**: 「地図に出す名前」で、駅名・市区町村名・町名を選べます。メッシュの表にも「場所」と「近い駅」が付きます。小さく出ている名前は、地図を拡大すると読めます。すっきりさせたいときは「名前の数」を「少なめ」にします

**住所しかない**: 「住所から位置」で、緯度・経度の列を付けられます

**住所を調べられない（インターネットで調べる場合）**: 住所検索のサービスが混んでいるか、通信が切れています。数分から数時間おいて、もう一度押してください。調べ終わった分は残っています。急ぐときは「ダウンロードした住所データ」に切り替えます

**重い**: 件数をしぼるか、行政区域は使う都道府県だけのファイルにします

**まちがえて列を足した**: 「1つ前に戻す」を押します

**作業が消えた**: ページを閉じたり、しばらく放っておくと、中身は消えます。画面の一番下の「今の表をCSVで保存」で残してください

**会社のデータ**: インターネットに公開した版では、選んだファイルが外部のサーバーに送られます。顧客の住所などは入れないでください
'''
# ---------- 地域マップ（都道府県・市区町村ごとの数値） ----------
AREA = {'北海道・東北': range(0, 7), '関東': range(7, 14), '中部': range(14, 23), '近畿（三重を含む）': range(23, 30), '中国・四国': range(30, 39), '九州・沖縄': range(39, 47)}
ROMAN = 'hokkaido aomori iwate miyagi akita yamagata fukushima ibaraki tochigi gunma saitama chiba tokyo kanagawa niigata toyama ishikawa fukui yamanashi nagano gifu shizuoka aichi mie shiga kyoto osaka hyogo nara wakayama tottori shimane okayama hiroshima yamaguchi tokushima kagawa ehime kochi fukuoka saga nagasaki kumamoto oita miyazaki kagoshima okinawa'.split()


def plain(t):
    """名前の書き方のちがい（全角・空白・頭の番号や郵便番号・ヶとケ）をなくす"""
    t = re.sub(r'\s', '', unicodedata.normalize('NFKC', str(t))).replace('ヶ', 'ケ').replace('檮', '梼')
    return re.sub(r'^[〒\d\-_:.]+(?=\D)', '', t)


def pref_no(t, code=False):
    """都道府県の番号（0〜46）。「東京都」「東京」「13東京都」「Tokyo」「東京都杉並区…」に対応。分からなければ -1"""
    if t is None or t != t:
        return -1
    if code:   # 都道府県コード（13）や、団体コード（13000、130001）
        m = re.fullmatch(r'(\d{1,2})(000\d?)?(\.0)?', str(t).strip())
        return int(m[1]) - 1 if m and 1 <= int(m[1]) <= 47 else -1
    t = plain(t)
    for i, p in enumerate(PREF_NAME):
        if t.startswith(p) or t == (p if i == 0 else p[:-1]):
            return i
    e = re.sub(r'(-?(ken|fu|to|do)|prefecture|pref\.?)$', '', t.lower())
    return next((ROMAN.index(v) for v in (t.lower(), e) if v in ROMAN), -1)


def city_book():
    """市区町村の名前 → (県の番号, 名前, 緯度, 経度)。「横浜市」のような、区に分かれた市の全体も入れる"""
    if 'city_b' not in S:
        c = cities()
        b, whole = {}, {}
        for p, n, y, x in zip(c['pref'].map(PREF_NAME.index), c['city'], c['y'], c['x']):
            v = (p, n, y, x)
            for k in {plain(n), re.sub('^.+?郡(?=.+[町村]$)', '', plain(n))}:
                b[p, k] = v
            m = re.fullmatch('(.+?市)(.+区)', n)
            if m:
                whole.setdefault((p, m[1]), []).append((y, x))
        for (p, n), v in whole.items():
            b.setdefault((p, plain(n)), (p, n, *np.mean(v, 0)))
        every = {}
        for (p, k), v in b.items():
            every.setdefault(k, []).append(v)
        S.city_b = b, every
    return S.city_b


def city_of(t, p=-1):
    """市区町村の名前（住所でもよい）→ (県の番号, 名前, 緯度, 経度)。分からない・同じ名前が2つ以上あるときは None"""
    if t is None or t != t:
        return None
    b, every = city_book()
    t = plain(t)
    q = next((i for i, n in enumerate(PREF_NAME) if t.startswith(n)), -1)
    if q >= 0:
        t, p = t[len(PREF_NAME[q]):], q
    for n in range(min(len(t), 14), 1, -1):   # 長い名前から順に合わせる（「横浜市」より「横浜市西区」を先に）
        v = b.get((p, t[:n])) if p >= 0 else (every.get(t[:n], [None]) if len(every.get(t[:n], [None])) == 1 else [None])[0]
        if v:
            return v
    return None


def region_cols(df):
    """都道府県の名前が入っていそうな列と、市区町村の名前が入っていそうな列（合う割合が高い順）"""
    P, C = [], []
    for c in df:
        u = df[c].dropna().unique()[:120]
        code = bool(re.search('都道府県|県コード|県番号|^pref', str(c), re.I))
        if not len(u) or is_date_like(df[c]):
            continue
        a = np.mean([pref_no(v) >= 0 or (code and pref_no(v, True) >= 0) for v in u])
        if a > .5:
            P.append((a + .1 * code, c))
        if not pt.is_numeric_dtype(df[c]):
            a = np.mean([city_of(v) is not None or plain(v) in city_book()[1] for v in u])
            if a > .3:
                C.append((a, c))
    return [c for _, c in sorted(P, key=lambda v: -v[0])], [c for _, c in sorted(C, key=lambda v: -v[0])]


def to_num(s):
    """「1,234」「56%」「-」のような文字の数値も、数値にする。数値の列でなければ None"""
    if pt.is_bool_dtype(s) or pt.is_datetime64_any_dtype(s):
        return None
    if pt.is_numeric_dtype(s):
        return s.astype(float)
    t = s.dropna().astype(str).map(lambda v: re.sub(r'[,\s%円人件]', '', unicodedata.normalize('NFKC', v)).replace('△', '-').replace('▲', '-'))
    t = t[~t.isin(['', '-', '−', '…', '...', 'x', 'X', '***'])]
    v = pd.to_numeric(t, errors='coerce')
    return v.reindex(s.index).astype(float) if len(t) and v.notna().mean() > .8 else None


def paste_table(text):
    """貼り付けた文字を表にする。区切りはタブ・空白・カンマのどれでもよい。1行目に数値が無ければ、列の名前とみなす"""
    L = [v.strip() for v in unicodedata.normalize('NFKC', text.replace('\u3000', ' ')).splitlines() if v.strip()] if '\t' not in text else [v.strip('\r\n ') for v in text.splitlines() if v.strip()]
    isn = lambda v: bool(re.fullmatch(r'[-+△▲]?[\d,]*\.?\d+%?', v.strip()))
    if any('\t' in v for v in L):
        T = [v.split('\t') for v in L]
    elif np.mean([bool(re.search(r'[^\s,]\s+[-+△▲]?\d', v)) for v in L]) > .5:
        T = [v.split() for v in L]
    else:
        T = list(csv.reader(L))
    T = [[c.strip() for c in v] for v in T]
    n = max(map(len, T), default=0)
    if n < 2:
        raise ValueError('「東京都 120」のように、名前と数値を1行に1つずつ入れてください')
    T = [v + [''] * (n - len(v)) for v in T]
    head = T.pop(0) if not any(isn(c) for c in T[0]) else ['地域'] + (['数値'] if n == 2 else [f'数値{i}' for i in range(1, n)])
    if not T:
        raise ValueError('数値の行がありません')
    seen, names = {}, []
    for i, h in enumerate(head):
        h = h or f'列{i + 1}'
        seen[h] = seen.get(h, 0) + 1
        names.append(h if seen[h] == 1 else f'{h}_{seen[h]}')
    d = pd.DataFrame(T, columns=names).replace('', None)
    for c in d:
        v = to_num(d[c])
        if v is not None:
            d[c] = v.astype(int) if v.notna().all() and (v % 1 == 0).all() else v
    return d


def only_region(df):
    """位置の列が無く、都道府県か市区町村の名前がある表か（あれば、最初から地域マップを開く）"""
    if (guess(df, ['緯度', 'latitude', 'lat', 'y'], 20, 47) and guess(df, ['経度', 'longitude', 'lon', 'lng', 'x'], 120, 155)) or any(mesh_level(df[c]) for c in df):
        return False
    return any(region_cols(df))


def sample_pref():
    r = np.random.default_rng(5)
    c = cities().groupby('pref', sort=False).size().reindex(PREF_NAME).to_numpy()
    n = (r.gamma(3, 6, 47) + c * r.uniform(.3, 1.2, 47)).round().astype(int)
    n = (n * [{'東京都': 9, '神奈川県': 6, '大阪府': 4, '愛知県': 3, '埼玉県': 2, '千葉県': 2, '兵庫県': 3, '福岡県': 2}.get(p, .7) for p in PREF_NAME]).astype(int)
    return pd.DataFrame({'都道府県': PREF_NAME, '応募数': (n * r.uniform(8, 20, 47)).round().astype(int), '求人数': n, '前の月との差': r.normal(0, 25, 47).round().astype(int)})


# 2020年国勢調査の人口（総務省統計局）と、おおよその面積 km²（北海道から沖縄県の順）
POP = [5224614, 1237984, 1210534, 2301996, 959502, 1068027, 1833152, 2867009, 1933146, 1939110, 7344765, 6284480, 14047594, 9237337, 2201272, 1034814, 1132526, 766863, 809974, 2048011, 1978742, 3633202, 7542415, 1770254,
       1413610, 2578087, 8837685, 5465002, 1324473, 922584, 553407, 671126, 1888432, 2799702, 1342059, 719559, 950244, 1334841, 691527, 5135214, 811442, 1312317, 1738301, 1123852, 1069576, 1588256, 1467480]
KM2 = [83409, 9642, 15270, 7273, 11635, 9327, 13783, 6096, 6408, 6362, 3797, 5158, 2188, 2417, 12578, 4255, 4185, 4190, 4471, 13555, 10621, 7769, 5172, 5775,
       4017, 4610, 1907, 8398, 3691, 4718, 3507, 6703, 7112, 8473, 6105, 4145, 1870, 5664, 7099, 4984, 2441, 4118, 7403, 6336, 7732, 9172, 2269]


def pref_shapes():
    """都道府県の形（アプリの中に入れてある）"""
    import shapely
    if 'pref_g' not in S:
        out = []
        for a in zlib.decompress(base64.b85decode(PREF_Z)).decode().split('|'):
            out.append(shapely.multipolygons([shapely.Polygon(np.array(q.split(), int).reshape(-1, 2).cumsum(0) / 500) for q in a.split(';')]))
        S.pref_g = out
    return S.pref_g


@st.cache_data(ttl=7 * 24 * 3600, max_entries=20, show_spinner='市区町村の境界を読み込んでいます…')
def city_shapes(ps):
    """県の番号 → {(県の番号, 市区町村名): 形}"""
    import shapely
    with ThreadPoolExecutor(6) as ex:
        raw = list(ex.map(fetch.__wrapped__, [URL_CITY.format(code=f'{p + 1:02}') for p in ps] if len(ps) <= 8 else [URL_CITY_ALL]))
    out = {}
    for t in raw:
        for f in json.loads(t)['features']:
            q = f['properties']
            a, b, c = q.get('N03_001'), q.get('N03_003') or '', q.get('N03_004') or ''
            if a in PREF_NAME and c and f['geometry'] and PREF_NAME.index(a) in ps and c != '所属未定地':
                k = (PREF_NAME.index(a), (b if b != c and b[-1:] in ('市', '郡') else '') + c)
                g = shapely.make_valid(shapely.geometry.shape(f['geometry']))
                out[k] = out[k].union(g) if k in out else g
    return out


def km2(gs):
    """形 → おおよその面積（km²）"""
    import geopandas as gpd
    return (gpd.GeoSeries(gs, crs=4326).to_crs('+proj=laea +lat_0=36 +lon_0=138 +datum=WGS84 +units=m').area / 1e6).to_numpy()


def tint(v, how):
    """塗り分けの色と凡例。プラスとマイナスがあるときは、0を境に青とオレンジに分ける"""
    s = pd.Series(v, dtype=float)
    k = s.dropna()
    if (k < 0).any() and (k > 0).any():
        a = k.abs()
        q = [a.max() / 3, a.max() * 2 / 3] if how == '同じ幅' else list(a.quantile([1 / 3, 2 / 3]))
        e = np.array([-a.max(), -q[1], -q[0], 0, q[0], q[1], a.max()])
        ramp = [[191, 96, 16], [236, 150, 70], [250, 212, 170], RAMP[0], RAMP[2], RAMP[4]]
    elif how == '同じ幅' and k.nunique() > 1:
        e, ramp = np.linspace(k.min(), k.max(), 6), RAMP
    else:
        return colors_for(s)[0], [i for i in colors_for(s)[1] if i[1] != '欠損']
    at = np.clip(np.searchsorted(e, s.fillna(0), side='right') - 1, 0, len(ramp) - 1)
    return [ramp[i] if ok else GRAY for i, ok in zip(at, s.notna())], [(c, f'{short(e[i])}〜{short(e[i + 1])}') for i, c in enumerate(ramp)]


def big(v):
    """丸の横に出す、短い数値（12.3万 など）"""
    for k, u in ((1e12, '兆'), (1e8, '億'), (1e4, '万')):
        if abs(v) >= k:
            return f'{v / k:,.3g}{u}' if abs(v) < 1000 * k else f'{v / k:,.0f}{u}'
    return f'{v:,.0f}' if v == round(v) else f'{v:,.3g}' if abs(v) < 1000 else f'{v:,.0f}'


def by_place(la, lo):
    """緯度・経度 → 市区町村（県の番号, 名前, 緯度, 経度）。町名のデータを読める広さなら、一番近い町で決める"""
    c = cities()
    ok = np.isfinite(la) & np.isfinite(lo) & (la > JP[0]) & (la < JP[1]) & (lo > JP[2]) & (lo < JP[3])
    out = [None] * len(la)
    if not ok.any():
        return out, ''
    y, x = la[ok], lo[ok]
    c = c[(c['y1'] > y.min() - .01) & (c['y0'] < y.max() + .01) & (c['x1'] > x.min() - .01) & (c['x0'] < x.max() + .01)]
    w = near_towns(y.min(), y.max(), x.min(), x.max()) if 0 < len(c) <= 60 else None
    if w is None:
        w, how = cities(), '一番近い市区町村の中心で決めた目安です。全国の町で試すと、県は約99%、市区町村は約8割が合いました。範囲をせまくすると（市区町村60個まで）、町名で決めるのでもっと合います。'
    else:
        w, how = w.drop(columns=['y', 'x']).merge(c.drop_duplicates('city')[['city', 'pref']], on='city', how='left').assign(y=w['y'].to_numpy(), x=w['x'].to_numpy()), '一番近い町名で決めました（境目では、となりに入ることがあります）。'
    d, at = tree(w['y'], w['x']).query(np.radians(np.c_[y, x]))
    b = city_book()[0]
    p, n = w['pref'].to_numpy()[at[:, 0]], w['city'].to_numpy()[at[:, 0]]
    for i, a, q, m in zip(np.flatnonzero(ok), p, n, d[:, 0] * R):
        if m < 40000:
            out[i] = b.get((PREF_NAME.index(a), plain(q)))
    return out, how


def page_bubble(df, la, lo):
    pos = (np.isfinite(la) & np.isfinite(lo)).any()
    P, C = region_cols(df)
    need(P or C or pos, '都道府県か市区町村の名前の列が見つかりません。「東京都」「東京」「杉並区」のような名前の列がある表を選んでください。「データを選ぶ」の中で、数値を貼り付けることもできます。')
    city = st.radio('まとめる単位', ['都道府県', '市区町村'], index=0 if P or not C else 1, horizontal=True) == '市区町村'
    look = st.radio('表し方', ['丸（バブル）', '塗り分け（コロプレス）', '両方'], horizontal=True, help='人数や件数は丸、率や「人口あたり」は塗り分けが向いています')
    fill, ball_ = look[0] != '丸', look[0] != '塗'
    GEO = '（緯度・経度から）'
    hit = C if city else list(dict.fromkeys(P + C))
    rest = [c for c in df if c not in hit and not pt.is_numeric_dtype(df[c])]
    src = st.selectbox('場所の名前の列', hit + ([GEO] if pos else []) + rest, key=f'bub:src{city}{S.get("load_no", 0)}')
    how, bad = '', []
    if src == GEO:
        R_, how = by_place(la, lo)
    else:
        u = {v: (pref_no(v) if pref_no(v) >= 0 or not re.search('都道府県|県コード|県番号|^pref', str(src), re.I) else pref_no(v, True)) for v in df[src].dropna().unique()}
        if city:
            pc = st.selectbox('都道府県の列', ['（なし）'] + [c for c in P if c != src], index=1 if [c for c in P if c != src] else 0, help='「府中市」のように、同じ名前の市があるときに使います')
            pn = {v: max(pref_no(v), pref_no(v, True)) for v in df[pc].dropna().unique()} if pc in df else {}
            memo = {}
            R_ = []
            for v, p in zip(df[src], df[pc] if pc in df else [None] * len(df)):
                if (v, p) not in memo:
                    memo[v, p] = city_of(v, pn.get(p, -1))
                R_.append(memo[v, p])
        else:
            R_ = [(u.get(v, -1),) if u.get(v, -1) >= 0 else None for v in df[src]]
            if src in C:   # 「杉並区」だけの列でも、県が1つに決まれば使う
                m = {v: city_of(v) for v in df[src].dropna().unique() if u.get(v, -1) < 0}
                R_ = [a or m.get(v) for a, v in zip(R_, df[src])]
        bad = [str(v) for v in pd.Series([v for v, a in zip(df[src], R_) if a is None], dtype=object).dropna().unique()]
    cen = cities().groupby('pref')[['y', 'x']].median().reindex(PREF_NAME).to_numpy()
    t = pd.DataFrame([(a[0], a[1] if city else '') if a else (-1, '') for a in R_], columns=['_p', '_c'], index=df.index)
    where = {(a[0], a[1]): (a[2], a[3]) for a in R_ if a} if city else {(i, ''): tuple(cen[i]) for i in range(47)}
    if city and src != GEO:   # 「横浜市」と「横浜市西区」の両方がある表は、市の全体の行を外す（2回数えないため）
        ward = {(p, m[1]) for p, n in set(zip(t['_p'], t['_c'])) for m in [re.fullmatch('(.+?市)(.+区)', n)] if m}
        z = pd.Series([k in ward for k in zip(t['_p'], t['_c'])], index=t.index)
        if z.any():
            t.loc[z, '_p'] = -1
            st.caption(f'区ごとの行があるので、市の全体の行は外しました（{"、".join(sorted({n for p, n in ward})[:5])}）。')
    nums = {}
    for c in df:
        if c != src and c not in P and not re.search('^(緯度|経度|lat|lon|lng|latitude|longitude)$|コード|番号', str(c), re.I) and (v := to_num(df[c])) is not None and not is_id_like(df[c]):
            nums[c] = v
    dup = t[t['_p'] >= 0].duplicated().any()
    use = t['_p'] >= 0
    need(use.any(), f'「{src}」から、場所が分かる行がありません。別の列を選んでください。')
    yearly = [c for c in df if re.search('年|時点|調査', str(c)) and not re.search('年齢|年収|年間|年商|年代', str(c)) and 2 <= df[c].nunique() <= 100]
    if dup:
        sel = [c for c in df if c != src and 2 <= df[c].nunique() <= 100]
        a, b = st.columns(2)
        fc = a.selectbox('しぼる列', ['（しぼらない）'] + sel, index=sel.index(yearly[0]) + 1 if yearly else 0, help='年ごとの行がある表は、1つの年にしぼらないと、全部の年を足してしまいます')
        if fc in df:
            vs = sorted(df[fc].dropna().unique(), key=lambda v: (isinstance(v, str), v))
            use &= df[fc] == b.selectbox('値', vs, index=len(vs) - 1, format_func=str)
    CNT = '行の数（件数）'
    opts = [c for c in nums if c not in yearly] + [CNT] + [c for c in nums if c in yearly]
    val = st.selectbox('丸の大きさにする数値' if ball_ else '塗り分ける数値', opts, index=opts.index(CNT) if src == GEO else 0, key='bub:val')
    agg = st.radio('同じ場所の行は', ['合計', '平均'], horizontal=True, help='人数や売上は合計、率や単価は平均が向いています') if val != CNT and t[use].duplicated().any() else '合計'
    SAME = '丸と同じ数値'
    if look == '両方':
        cc = st.selectbox('塗り分ける数値', [SAME] + [c for c in opts if c != val])
    else:
        cc = SAME if fill else st.selectbox('色', ['1色（マイナスはオレンジ）', SAME] + [c for c in opts if c != val])
    tgt = val if look != '両方' or cc == SAME else cc   # 割合に直す数値
    per = 'そのまま'
    if agg == '合計':
        per = st.selectbox('塗り分けを割合に直す' if look == '両方' else '割合に直す', ['そのまま'] + ([] if city else ['人口10万人あたり']) + ['1km²あたり'] + [f'{c} で割る' for c in opts if c not in (tgt, CNT)],
                           help='人口は2020年の国勢調査です。「◯◯ で割る」は、その列の合計で割ります（例: 応募数 ÷ 求人数）')
    f = {'合計': lambda g: g.sum(min_count=1), '平均': lambda g: g.mean()}[agg]
    g = t[use].groupby(['_p', '_c'])
    col = lambda c: g.size().astype(float) if c == CNT else f(nums[c][use].groupby([t['_p'][use], t['_c'][use]]))
    d = pd.DataFrame({val: col(val)})
    if cc in opts:
        d[cc] = col(cc)
    key = d.index.tolist()
    # 市区町村の形（塗り分けか、面積で割るときだけ読み込む）
    SH = {}
    if city and (fill or per == '1km²あたり'):
        ps = tuple(sorted({p for p, _ in key}))
        got = soft('市区町村の境界', lambda: city_shapes(ps)) if URL_CITY else None
        if got:
            import shapely
            book = {(p, plain(n)): (n, q) for (p, n), q in got.items()}
            for p, n in key:
                if (p, plain(n)) in book:
                    SH[p, n] = book[p, plain(n)][1]
                elif n.endswith('市'):   # 「横浜市」は、区の形を全部つなげる
                    w = [q for (a, m), (_, q) in book.items() if a == p and m.startswith(plain(n)) and m.endswith('区')]
                    if w:
                        SH[p, n] = shapely.union_all(w)
        else:
            fill = False
            st.info('市区町村の境界が無いので、丸で出します。')
    elif not city:
        SH = {(i, ''): q for i, q in enumerate(pref_shapes())}
    main = tgt
    if per != 'そのまま':
        if per == '人口10万人あたり':
            low = np.array([POP[p] / 1e5 for p, _ in key])
        elif per == '1km²あたり':
            if city:
                a = dict(zip(SH, km2(list(SH.values())))) if SH else {}
                low = np.array([a.get(k, np.nan) for k in key])
            else:
                low = np.array([KM2[p] for p, _ in key], float)
        else:
            low = col(per[:-4]).reindex(d.index).to_numpy(float)
        main = f'{tgt} ÷ {per[:-4]}' if per.endswith('で割る') else f'{tgt}（{per}）'
        d[main] = d[tgt].to_numpy(float) / np.where(low > 0, low, np.nan)
        d[main] = d[main].map(lambda v: float(f'{v:.4g}') if v == v else v)
    d = d.reset_index()
    d.insert(0, '場所', [PREF_NAME[p] + (n and ' ' + n) for p, n in zip(d['_p'], d['_c'])])
    size = val if look == '両方' else main   # 丸の大きさ
    lead = main if fill or look != '両方' else val   # 並べ替えの基準
    here = sorted(d['_p'].unique())
    zone = st.selectbox('見る範囲', ['全部'] + [k for k, v in AREA.items() if set(v) & set(here)] + ([PREF_NAME[i] for i in here] if city else []), help='関東のように県が混み合う所は、しぼると見やすくなります')
    zp = set(range(47)) if zone == '全部' else set(AREA[zone]) if zone in AREA else {PREF_NAME.index(zone)}
    d = d[d['_p'].isin(zp)]
    none = d[d[lead].isna()]['場所'].tolist()
    d = d.dropna(subset=[lead])
    need(len(d) and d[size].abs().max() > 0, '地図に出せる数値がありません。別の列を選んでください。')
    d = d.sort_values(size, key=np.abs, ascending=False).reset_index(drop=True)   # 大きい丸を先に描き、小さい丸を上に重ねる
    a, b = st.columns(2)
    few = len(d) <= 15
    big_r = a.slider('一番大きい丸', 10, 80, (50 if few else 28 if len(d) <= 60 else 22) // (1 if look != '両方' else 2) + (4 if look == '両方' else 0), key=f'bub:r{few}{len(d) <= 60}{look}') if ball_ or not fill else 0
    way = a.selectbox('色の分け方', ['同じ数ずつ', '同じ幅'], help='同じ数ずつ: 色ごとの地域の数をそろえます（差が見えやすい）。同じ幅: 数値の幅をそろえます（飛びぬけた所が目立つ）') if fill else ''
    lab = b.selectbox('地図に付ける文字', ['名前と数値', '名前', '数値', 'なし'], index=0 if few else 1, key=f'bub:l{few}', help='重なる文字は小さく出します。地図を拡大すると読めます')
    ball_ = ball_ or not fill
    top = d[size].abs().max()
    rad = np.maximum(big_r * np.sqrt(d[size].abs().fillna(0) / top), 2) if ball_ else pd.Series(14., index=d.index)
    yx = np.array([where[k] for k in zip(d['_p'], d['_c'])])
    out = d.drop(columns=['_p', '_c'])
    unit = '' if not t[use].duplicated().any() else f'（{agg}）'
    nm = {c: c + unit for c in (val, cc) if c in out and c != CNT}
    out = out.rename(columns=nm)
    size_n, lead_n = nm.get(size, size), nm.get(lead, lead)
    if per == 'そのまま' and (val == CNT or agg == '合計') and (d[val] >= 0).all():
        out['割合(%)'] = (d[val] / d[val].sum() * 100).round(1)
    tip = tips(out, list(out.columns))
    L, leg, box = [], [], []
    if fill:
        colr, leg = tint(d[main], way)
        look_up = {k: (c, w) for k, c, w in zip(zip(d['_p'], d['_c']), colr, tip)}
        feats = []

        def put(shape, c, w):
            feats.append({'type': 'Feature', 'geometry': shape.__geo_interface__, 'properties': {'c': c}, 'tip': w})
        back = {(p, n): q for (p, n), q in (got or {}).items() if p in set(d['_p'])} if city else {k: q for k, q in SH.items() if k[0] in zp}
        full = {(p, plain(n)) for p, n in look_up}
        for (p, n), q in back.items():   # データが無い所は灰色
            m = re.fullmatch('(.+?市)(.+区)', plain(n))
            if (p, plain(n)) not in full and not (m and (p, m[1]) in full):
                put(q, [215, 215, 215], f'{PREF_NAME[p]} {n}\nデータなし')
        gray = len(feats)
        for k, (c, w) in look_up.items():
            if k in SH:
                put(SH[k], c, w)
                part = max(getattr(SH[k], 'geoms', [SH[k]]), key=lambda v: v.area)   # 離れた島で地図が広がりすぎないように、一番大きい部分で範囲を決める
                box.append(part.bounds)
        L.append(pdk.Layer('GeoJsonLayer', {'type': 'FeatureCollection', 'features': feats}, get_fill_color='properties.c', get_line_color=[255, 255, 255], line_width_min_pixels=1, opacity=.7, pickable=True))
        leg = leg + ([([215, 215, 215], 'データなし')] if gray else [])
        lost = [w for w, k in zip(d['場所'], zip(d['_p'], d['_c'])) if k not in SH]
        if lost:
            st.caption(f'境界のデータに無くて、塗れない所: {"、".join(lost[:10])}')
    if ball_:
        two = (PAL[1], PAL[4]) if fill else (PAL[0], PAL[1])
        if fill or cc.startswith('1色'):
            bc = [two[0] if v >= 0 else two[1] for v in d[size]]
            minus = [(two[0], 'プラスの丸'), (two[1], 'マイナスの丸')] if (d[size] < 0).any() else []
        else:
            bc, minus = colors_for(d[main if cc == SAME else cc])
        m = pd.DataFrame({'la': yx[:, 0], 'lo': yx[:, 1], 'r': rad, 'c': [list(v) for v in bc], 'tip': tip})
        L.append(pdk.Layer('ScatterplotLayer', m, get_position='[lo, la]', get_radius='r', radius_units="'pixels'", get_fill_color='c', opacity=.7 if fill else .55, pickable=True, stroked=True, get_line_color=[255, 255, 255], line_width_min_pixels=1))
    short_ = [n if city else (PREF_NAME[p] if p == 0 else PREF_NAME[p][:-1]) for p, n in zip(d['_p'], d['_c'])]
    short_ = [re.sub('^.+?郡(?=.+[町村]$)', '', n) for n in short_]
    word = [big(v) if v == v else '-' for v in d[lead]]
    text = {'名前と数値': [f'{n} {v}' for n, v in zip(short_, word)], '名前': short_, '数値': word}.get(lab, [])
    if box:
        x = np.array(box)
        vy, vx = np.r_[x[:, 1], x[:, 3]], np.r_[x[:, 0], x[:, 2]]
    else:
        vy, vx = yx[:, 0], yx[:, 1]
    if city and len(d) > 20:   # 小笠原のような遠い島は、最初の表示の範囲から外す
        q = lambda v: np.abs(v - np.median(v)) <= 5 * np.quantile(np.abs(v - np.median(v)), .8) + .05
        keep = q(vy) & q(vx)
        vy, vx = vy[keep], vx[keep]
    draw(L, vy, vx, 560, own=list(zip(text, yx[:, 0], yx[:, 1], rad)), pad=1.1 if box and len(vy) < 60 else 1.35)
    if fill:
        legend(leg, main if main == lead_n else lead_n)
    if ball_:
        c = PAL[1] if fill else PAL[0]
        ball = lambda k, v: f'<span style="display:inline-flex;align-items:center;gap:6px;margin-right:16px"><span style="display:inline-block;width:{k}px;height:{k}px;border-radius:50%;background:rgba({c[0]},{c[1]},{c[2]},.6)"></span>{html.escape(big(v))}</span>'
        st.markdown(f'<div style="font-size:14px">丸の広さが数値の大きさ: {html.escape(size_n)}<br>{ball(2 * big_r, top)}{ball(big_r, top / 4)}</div>', unsafe_allow_html=True)
        legend(minus, '' if fill or cc.startswith('1色') else size_n if cc == SAME else nm.get(cc, cc))
    if fill:
        st.caption('境界: [国土数値情報（行政区域データ）](https://nlftp.mlit.go.jp/ksj/)（国土交通省、2021年）を加工。形は粗くしてあり、小さい島は省いています。')
        if per == 'そのまま' and agg == '合計' and not (d[main] < 0).any():
            st.caption('人数や件数をそのまま塗ると、人口の多い所や面積の広い所が目立ちます。くらべるときは「割合に直す」が向いています。')
    if per == '人口10万人あたり':
        st.caption('人口: 2020年国勢調査（総務省統計局）。')
    if per == '1km²あたり':
        st.caption('面積は、境界の形から計算したおおよその値です。')
    if how:
        st.caption(how)
    if ball_:
        st.caption(f'丸の位置は、{"市区町村" if city else "都道府県"}のだいたいの真ん中です。県庁や役所の場所ではありません。')
    if bad:
        st.caption(f'場所が分からず、使っていない名前: {"、".join(bad[:8])}{f" など{len(bad)}個" if len(bad) > 8 else ""}')
    if none:
        st.caption(f'数値が出せない所: {"、".join(none[:10])}{f" など{len(none)}か所" if len(none) > 10 else ""}')
    lack = [p for i, p in enumerate(PREF_NAME) if i not in here]
    if not city and zone == '全部' and 0 < len(lack) <= 20:
        st.caption(f'表に無い県: {"、".join(lack)}')
    st.subheader('多い順' if main == tgt else '高い順')
    rank = out.sort_values(lead_n, ascending=False).reset_index(drop=True)
    rank.insert(0, '順位', rank[lead_n].rank(ascending=False, method='min').astype(int))
    show(rank, hide_index=True)
    download(rank, 'area_map.csv')


HELP = {
'地域マップ': '''
**できること**: 都道府県や市区町村ごとの数値を、丸の大きさ（バブル）か、地域の塗り分け（コロプレス図）で地図に出します。緯度・経度の無い表でも使えます。

**使える表**
- 「東京都」「東京」「13 東京都」「Tokyo」のような県の名前と、数値の列がある表
- 市区町村の名前や、住所の列がある表
- 緯度・経度がある店などの表（県や市ごとの件数や合計を出します）
- 「データを選ぶ」の中の「数値を貼り付ける」に、「東京都 120」のように1行ずつ入れたもの

**手順**
1. 「まとめる単位」で、都道府県か市区町村を選ぶ
2. 「表し方」を選ぶ
   - **丸**: 人数・件数・売上など、量を見るとき
   - **塗り分け**: 率や「人口あたり」など、割合をくらべるとき
   - **両方**: 丸で量、塗り分けで率を、いっしょに見るとき
3. 出したい数値を選ぶ
4. 地域の大きさをそろえてくらべるなら「割合に直す」を選ぶ（人口10万人あたり・1km²あたり・別の列で割る）
5. 「地図に付ける文字」で、名前や数値を出す（地域や丸を押すと、いつでも数値が見られます）
6. 県が混み合う所は、「見る範囲」で関東などにしぼるか、地図を拡大する

**注意**
- 年ごとの行がある表は「しぼる列」で1つの年を選びます。しぼらないと、全部の年を足します
- 率や平均の列は、「同じ場所の行は」を「平均」にします（件数の重みは付けません）
- 人口の多い県は、たいていの数値が大きくなります。くらべるときは「人口10万人あたり」も見ます（2020年国勢調査の人口。市区町村には無いので、人口の列がある表で「◯◯ で割る」を使います）
- 塗り分けの灰色は、データが無い所です
- 市区町村の境界は2021年1月のものです。その後に区や市が変わった所は、塗れないことがあります
- 「合計」「全国」の行は、自動で外れます
''',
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

**2つの数の関係**: 「働く人が多い所ほど、マッサージ店も多い？」のような問いを、散布図と相関で確かめます。
- 働く人の数（従業者数、2021年）は、人口といっしょに自動で読み込みます。国勢調査の人口は「住んでいる人」です
- **ほかの店の多さをそろえると**: 駅前や繁華街は、どの店も多くなります。その分を引いても関係が残るかを見ます
- 関係があっても、原因とは限りません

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

**業種ごとの近さの比較**: 下の方で、「コンビニは駅周辺だけ？」のような問いに答えます。
- 「調べる業種」と「近くとみなす距離」を選ぶと、文章で結果が出ます
- **土地全体**との比較: 駅の近くが広い街では、どの店も駅の近くになります。そこで、場所をでたらめに選んだときの割合とくらべます
- **ほかの業種**との比較: 商店はもともと駅前に多いので、ほかの店より多いかも見ます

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
1. 「かたまりを作る業種」を選ぶ（空なら全部。いくつでも選べる）
2. 2つ以上なら「作り方」を選ぶ
   - **まとめて**: ちがう業種の店も、近ければ1つのかたまりになる（飲食街を探すときなど）
   - **別々に**: 「カフェ1」「ラーメン1」のように、業種ごとに作る（どの業種がどこに固まるかを比べるとき）
3. 「となりとみなす距離」を決める（街なかなら200〜500m）
4. 「かたまりとみなす最少の数」を決める（業種をしぼったときは最初は5。3〜5が目安）
5. 地図を見ながら、2つの数字を調整する

業種の列は「業種」「種類」などの名前から自動で選びます。ちがうときは「業種の列」で選び直します。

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


# 全国の市区町村の位置（Geolonia 住所データ CC BY 4.0 から作った表を、小さくまとめたもの。さわらない）
PREF_Z = (
    'c-q{(S*|6!t|T}WpMV3Rdf`m%4!*XFW=5{apDduh3YB$VoQS<w<1Uv-qcyAax}IvKtmhq1e_pd^et+E0+wXrrR-Sh~fB$p7f0>Vce><OnU-<ir=iT4`eQkYzw)6e`Ykz;&{{ByY>ixU({nWXCf4+Yi'
    '-%r)=UH<-L)!%h}uk-g?wS2Es=Y8|}{ab(je#V}^e`t@5=YEX!{pmb*|8KqjSpVMc@8|aYOY?Wy&-Y91`|rQ6bHAwJ)7S48mcO)pANqT%??3*2ZQd_mzmGk?|NcJ8_n+<ifBpNh`dyRn($w#j$9;q9'
    'Uv%Fq`F*o?ugU$s%|B0V-`Dwj@$XChy~X#1{b&5GPyF+J<9i9l{rm5W|GoPCr1%PdSL(jr_YLdc`+k>h-)~gEfBE~=e|Pxr`j77?zstP8cU<2Ww|jjnzUO(``F^$DKX&})^h^GJzd8J})bH=_hq<5g'
    '+<U+8W&Qgt|8Rd-<nPz+digHcxL2<}-;%mlxZ7PC>-$#UD}2|X-T!mH{l=GH->30~*!}13wQl!jEx(uFr7r$??B0>Pvc5mA`>yw0`dzm3dm;a^jz#5n`P?P#Km9G}Z}A?!mA`>4zuWJ^Lb^-9Di%%0'
    'ANT!%hFj%t>ualj|6BYb`YZTqx);yi`o3Q?uAPog+V8Inti=12{QbcFf*V)s-tpI$;QhDzQr`n+-=g^Yg5P5|?<)CLXZ2-wm&m#w?_1ONy3X&Bx}W>Il!k}?dmz6T;6wB+gZtsXM{j<&skQHa>)&O&'
    'fAc*L^IIw3f39!Qk8g#Z?}z%n3+#TfdprLA_3wxOUg7V9w!4PwcPahaeV^RE_paX}Y~O}azi06&_yT|bJHBsZ*p1Fz<LOo(zwX^1g8K{iwajoc>h}fx!NCn`xW(=J@b6vn#V_mKbNpuEaUA!-`!3P_'
    '&UU}reT{;p@M2HI62gjk{SFlDq~GVfTSUD(lYjKT|1Hnml=+-~w`uqe`rWg8XU2D@zURL@_gV0r*0+druf@8H_^n(z&3|z{<Np8tr~9#&|B^56dv*4A4;TLKd*6O9_;)e+W&Hcxi-K?e{mA<*G~aXH'
    'de`1vX4T)yukO=*clvJd_toxQ@<n>Tfqnmdx5>N3l<()iPjf%M`QtI}9X7uQ_g2^Yx8vTe66ecn*uVWm8-7I9`y<;=v%A~ketj?G8?x^Keh>XMZ1M+vXStWam*agA-=+P@_HFIkjqg+CkFtH|(mgos'
    'uFcwgpJ@+n+_)FVH?-<ckMB?4D)n_`1Lx4b&$e$OcU9cgUwN4LK~((*zEALM?8~oli?Vz9{Y1ZeNxQ%FZF6_u>785j-NE<$cK1Vfe1pIHSp6`&w`cl|YuNk0t8(tC^z9yYpAVaUO5asr{%1ewxlP{d'
    ')cw4_$CGV;*>NA{bJy*?yMA5oYW0V``q$jgz1>)%-y`o&;`CeU2h{dk-0t6%`&WL)c;^j^px<Bbe5gC0W7~S|>3?cCA^n=$Euikd`P$J!8UBxhCDi?8tS&!p`~~is!2hf9e=2_I?@#A0O)sGC|Mq(U'
    '>>hj7|6IMU88~$AGkLGjx%=($Wz%B!d9mzXFZ;gtt9QGq)t4!rh3~CzE!XdX)aKnU{1iNQjWxqc_&%%uka^AI`;8ykwPEp^p*Zw&(N8IxI`ZyT|GmPuRK`8Sy~^=w#QYTpx7>n9vtrxEM(3M@Ri3$i'
    'y88e6$42?ry}rHMfi<s&i$9+mzqb5L_D6I0n&%ZaKV}ZgY%hK8vg=->H2-MbcLo2od)D1;>~1@@{fRI4gMG(tzu&zc|AM}anLnCXWcOm)cOri;vRL5^RN4(YlRp|LL;C$Ie_-zBQc!(j|D0IY6aRHT'
    '_=_XPFV5XK`AFTbGx)1sZM+qQf7KD<FW~#G-QDXx^!W04hlU5F;6<vQIX($^`QpoI-mBBcy;dEYkzcD?qs;aavhMq#?gMd8rMKN(6-Q^?I6J=oxBc16|8B?s5B|pZ{p<bf#ZQV4>3hztF8mkL6KxN#'
    'do{l1cdze{R)5~Nb_0JKzlDCw{6WQjclfi|XS6vT-@32^7Cz=*8G@hV?uUH~+d$=kmp_I7f^Uvn-GTqs{SckYV524K-nV$W<h`Tm4X~dYPtxN1;K9-PHt$>-ch}0}{O*Fw_iwbL`u{g?!FY^^fcGoh'
    'y_c>P4}qc0zgBj(^Zwnw%e3>%*nZyL3dy`k^XJzWlRpKoudi3PY4dwG>~!@>&(cbZY<)-LgT=2aYUni!ciX{2>VBEq+WH<gAB(<+n@KFRj(w_eIX8SJo@-tAXW`j=jSpu<qw2>7@Box}`j&XID|&EW'
    'S2j`N7&hy>b3ei(P|o=ypfh3OU^{$zjMZ4Jv1IZ54L%H8r@mjoiX#o@yZKEyz9w<|7i&a3g~fZ$`=D*##VfY*sUi`}%24v->an;SJa`O$?R(e62dsSeyFqga_;26=Y_V_XwCnt{Ru@*m{q<+?OAD9q'
    'J*n}UFZ^`pJ)Nu@RgoNi8LVSmLWg*s#iGVP_+;rjS*TC+l^q=uyETVb03duDp549G<^^uhjdh;?9k1_2DOP{QE>f|}5U0VZvatO4jQPQ3{FAmjugv}XR$PyU7c+ff)Pc6KF-{&h{@{44w(%e}Rp^VY'
    'M)z`+(AGkqdzTSf%Zp*%`uM#q-nXw52eanAc3!UCr=#BP?Yn(;tLNrWjd^=`Uu$_MdV7nF4|IFr+p}L7<SWXXcZwHmu=05K<`~j*i-R65=T}vA|2uDV3&4!wUvZ#AH{)5*A0C{B0%_fj_r-hc?}gAd'
    '*XD4cu{o;P&n_CW97wx8<nnKd#`)WIr*G(;EzS0Jx_Enm=J`I!Xf3;gAwzJR0sY%vl=-dnQsjQI3ufSq#c6;NW~*Mj-<5x|No1z~x4Nyr&sS%kJhCc!QNL8pH>>8mhxukZ{Sz+VMNq0<6y*4Z^sNNn'
    '*9%ap<#+{dg>h%Qof-F@ozH4V^R#E+Y<`U>o5~pC7&Yp$?Mn(<#K!5SvcL;VKWG-VnW~q>9uyrp`yp-K3lE_;UUlMKy!SBdn)f(Z*gt(^A~az`yAn3glIobIovY))G!zgh)h17C^^q0(UsGw^y#~Nf'
    ';miP*yIIxwH!J*XR-=V1Jh2U(3XmN_H61n5Ag<2i4e#cC3!gU}8(5JR_uh|J?@gvZM@660R4`6lcED+XO0i9A=LeF>IvVxt(!r66;e8*QdvMfyhwdSB{FB@c?7MRxqIpXe#{>FB25;X#aroa-=fZ*C'
    'V)}OWetV{I5fH}|zt<giZ!kx>eWMr`?DDq(G=aH5=bN?*c-}|E{0A3a;JX#yjA1<3x(uZZx0d_X7XX|<6WQ$Ez3siQ=6id}`h9`rr``S7%bzyy{<^<_L;BYJe{5mSvF<1FsYkmo>g}5yTVEIB=|FYs'
    ';~(ku&XZW$_d|E<zZbRoj#>RYnO+t-s5T!*dhh)i{F;8i+;gSdg#fFcDUPPx#`Qde#v9SNJ8XHz!#<T=tzSm8#LW?+abIA2!BBz3qWcCU)x7n-s~Od1iSmEOR)bC}s?~d5;~{FPGK`4^+aA>6RY%rs'
    '##CM4-Q$^C|E+qyPP3MN7Y=Xlyl|!gB`$ZBU-)G32)#u}_l37E%+-8>9-+Qo2Db+Yj@JkEmPn4_&bxxgUBmrx2*ZzUzs_897loL7{_p$U|6BP;bO({Ke?=Pr{A%W2x8BaH5>z#mGZkNI@Vw}Rg8`6O'
    'XMf~HQo(Pfo)zfZzy?Fy%+zjo+_Wl;lNB+5*{WMpSsxD`syL>mdaXey@8~qbzGWP~p**hYiw7&i`Lqn$`F2_ho8*;FKyHsHAPZlQNUc5!4h?PROWn*+mt1jHb@XKeJ#sC$5?xn)`l0Q`o&RAy07-PD'
    'G(nWb`$lhNm)D}4L@X6Y-51Nc%kFikzuy&pd}Hq3%vG$$;uWWZXWqp5>E_2B;NZK*7tKcjGT!3tb}#Mj_v0(3S})(A?sObYo!1*ns$*deuHwnM<M@qTj_2dbs?PVG9mNP%%)svA2-o;+U9eP}UuyRA'
    '>+y$p@gnm;=$Nu_ZJv9T3m#{T63-J8@Or=Vt>D+=0PNkGUoZF3rF8#044BZ;Vak3l-SQ@)1M1^A_P!N1;)%Z7dsz&qeSv?U{l8V_9kY*7{dlT=eDF-dc-H4(Y&RbcBpSe{s7CHC;q}lUn0D9$8-b32'
    '{e18j{Os8N?G}n-VA2k>a7y;yJZpWc#OlOzf)ck?ZVHV>;Xt3>v;{P-qJ}EC@V0F)%1~>1ebW2_Zof2xb;!N+_sQG7*_)pUhN0~8Tk(CVzYE;=cR;L4P;29sZanENu49d3OMS@Q>DeXwHyZ2`0Jt7M'
    '`@OjA_i^MT)x53rP7MIK2~Qh1S~=zXPQ6y<$0Auv(-DiiH`q%7o#bQ|%{vbK?MMB1&>Z_AX64b|PpItga^7>cfA82Vo;vXqim!wOgAPu^o!()9llCo}=2P{Qyc!vf?`@im?`?J+@sLlzKp=bI&8ELN'
    'j^x)dz(M@Y9A>HCrRv{GT$Ly(XGR5ArsHE^Lq5Jq+@ssKG;A+_7w>Of&-Hgl%bG0!qjN{;j}L$_gsk5~JHM^BR@0QpFfOb<ZT(xTe?PX&f2{fTSh48*hAv#<|IKse-}flh*L@Sm0%MioorQ0G`yo5R'
    'k;EcO#~oH}|D09S2%iz}C<%-24d&Y%CfwUE*yKKCtdU+m{O6ug-mBcj0EPet`J|?Fkp;j}F;GXUAC}IQ@ZZJEr}^RNGwAg=ufx1}zYkmSll7o6xlc-0FOH{dU}W7eg{_37w-56Mo<OXu!7q3}+6o-M'
    't04<yDGeJM4j#478=dMBShIBUSI(ZjL7)C7?*#bP#c#sA-+Mp){k>jBXR;peFEGz-IOhGlG4Co0c?md=Fxc*1^s;VR;>BFfS-&sX{eCUKsE&T&)MKI1QHXMex$h1O4Cp?%%M0y0wmvvEeK7^W%CVCA'
    'u!<7RCKrx|zX3X9_}zK06OTOsK-FuIf<kRxsOztqxOeA{aE~A4<?;Dcbw1LipmYqzmlyFqO2sm~Wmdg+<Xp~I`3N=rc7Tn<BX2s;kag1B04Wnb0D!z=^4*9)Iq}aNjWh>rt&<yfPY@sD0<Uh^vM~a!'
    'anNh-u0bhg@;XBrx7#?Ee@kzldSHkjT^&o9CUiX}FW_!GP1uWu_EoLT#wu`v!CRw+Lf`944D6?Sn4Y^XaS}Lyv-~L7UJCe%ug03lsWccd8=h<LHO%P*i`RUs+CMR06Q11&vR2`UK(Q<S0lmY*jjnpd'
    'j?0H)O@l1XTw0z7`C$Q&@$k{ONUU*yxdY)Qpr$b**+Wr)b0o#0j$4rNrfC4fu^{IcFPN9C4E>6L{qbJ962?h?&)z14-Yz%N_Yv=9{p27_<|NH~$l#OD=by<fz7(#9p`4z)WF#YUNLbYN)u<OaveceS'
    'q`b$}No6I;7nj24GZD;N<`aC>y2S(W$>{xU6aFz(RGYfOg^jBT$X*)PMuBXFq%9l`3#6hU{?JGaBfRir=Q<O@Z0S;tXfOlCRO2;3%RHz83NFPUC%J=%cQ=Rjzg2es*uS+74W`k=@2K~yO4t)%?c$(^'
    'FHFV_5nl_uI*pJx&;SHsyo-%f+J)v&+nA;6(QztUOa)`aI<;ne^E_M_rapb4p$*J@#n)M}Cl&#)RqOm^mkdT+XMN}YxP!MOKnKJhU*Z$B!j1(|_?RvfMhozg@kJWH2LHLDlirV>eBgFVW6~MJ2R$?O'
    '(fkq6w7>c$J>j6$6%eA~UKB|KtG8tOR^={Xs5}b}DK_Yue5{`>pz!q;7zHbR?86C15d@L?m3U0ZC>t5ET(~?VVDySzneT}1zhIBu>XI=zU1=u;HmA??!I&d9t`Xzp6P0C&l4p=K6x16qyVD?v_0tPN'
    'F<EV77B$dxG3{vlf$?a&*ZE)Yu?+XZK>aUZi&Wr4JZQ0BUu>NuZHJp5XApwna8K&#HDLE^w!JMk-v|nC;*LJw@U$+nh;>a$u&jIn@q>eQ^xWu@ZpX60d~|fynVkm{UX3yFsVWYYsxz<hMXEU4g&)3w'
    'HwRugAPX;Kx>tzi&+ib7T)pY{Ub{Vb?+bDtLTFy25H+s;wJK)OHrSsLb_4N#QXp|ZisQ^eDGJfT;eWRP2UISz4ZhkU$Jk4MQ5&kt0$$^{0&W8=hSx^vUA@=`Ltv5yc|Qt(7hX~vLnqi_;zWvN4?2=z'
    'Q)>^Zhw{v5UQ9$k9RA-DxzY$rDgse4u$y8`a34R+W=t3&$aa3S2mq0RfNg{??DwxGIt>8!h6e3LJ4Xi9xfc&q?L*m&a|OKiH37u^_Y|Lk;!vq|AfHb6K0un<;~SR9XWe=I_o6r!WI#9z$%<6p0P(}*'
    'LNNJBb-&ndlMm2v48V7R*N0Gmv5O{RPvDANK`#g@J{DA2+r0V*f8Z_|O^`u)BnNV^6LgKxd^%Y$?EwyOkEo^5yiY0Fd#<NJf8p)%eHVXJ8mi3d+xF(8-<{7{!6E@?%<;p)F)MbCd!?snGebujo|1tb'
    'WS}(e!A|MI>mdMGA!0FS<gjOVAaVK_(C;h<K&dATxmkS(uKT|)Qp?$7->L9l#b^B^{GWZ5Uf=>dr~q`SgB<VAkh8@tuwf%&+JY72#qK0)qq?^1zLZ1nFDNS9p!{MsV2XID?USxoB(jG4)iH3dqTt1$'
    '27MXfQ767X4!aGgsc`kT#?)`a1lt8L5Q+H5#z+y^$G7l@BMQxNs&6?upm4XY>WG_NILj_RQ9<%Ef^P3s*bU4Z3jw<-E;WZ9zH?T9kw95HcfbzO*|$o`RjR(T6V1a&!TY1F{<z+y)FJ)5Pp(g!FmQjT'
    '&}J-x0x?3xhvywPE<NaF26;N@9~Rdf`XN>+l>~9WeqIC2T*>+l1#Vkc8OrkC2lRd_wp+>oR5kB)Hb@Gr(GQ3l6W7DVS%cGE$it4%jD^9PXnXx$e9jLJC{4!2*Rcbm*Ec+>gEE{!k_UIC{t*0j#x!=z'
    'hAH>!dsWC~4)@I$MGl5V=7X+si->#T91$=~8}40is7CDvFkF6hpj7gs-y8t25yC*>|1NgAU$#Fy^Dm#4!zCO_EQK~6BQFa81rM>^og%V@PWluF+h+k;XW+LX;nDUpL6m3@MSbSu7U!tkEhs~Z72TwD'
    'DxSbns?iw-mw{wx(+|vGID*iy0&p1KK(SZzm7KRTUH%qhY4U(yuM<iC8f<==U(Bj*0dtI3asUvwHv8PJH?2Vx>(WYGMhkhHA><>jFx2`unvYGxCmZEqJF@wf_?jn1!u+EFJ=~J*V6zyUt8v0Gg?t&f'
    'oumYt=9o>)6G8_lmN;fyyzEgn;2Lm5YCj#E-#q^!U4!PK&1s^InV`INkqsawvr6f+fSXQah7;Hpe>{H9Wueq0HDT+96e+n6et!W~R0G>2tzJ))V2+n&;0Af&=a*@)`DA6ymb|LaYYDz$MOg{%uHOb&'
    'b@}9oyK<yQ@*)SRSvR-Dn5&?EvZ+lfkny8}seH@?a0wV~=&*}EHYd0>E(}MPEwm2-VSOXI^C8F9Hm5?9I)H=EL7~#$ga7yQ`}-(=1Jjn4AnwEwiOqj!J|SrSV^@^1KCIN%M&HoHtpbSESSU8NhHMts'
    'ee=JG=l2S|hL!{0Z+Wpp(ZpRv-(c~IxyCrIkaSwtEkXbu`%JxJsaO$Dn}YdN+lf_<j}GGCOQyfm(QRSC*M#Dd6M<9XK=_F!4b(nNe`lJ&fuCMQQl65<PRcl~5U%JdaICWQr(zP^&wE^>Gby)L@DqOA'
    'U2cIL_~1!1|I@mk-mgQWa-Vu#(?sya?4Pm<b{6}d%00+~=-q^fQPJfEjBAX`6D5)>nG91<sl3*$b|%H?cLyxbBF|_G`)g#X0EwVVdN@IJQF6!b%`2F&MQHbBt)lnbXe#jopg2rQputem=vES?f|kGE'
    '!lZy*SG{kvIOf=V4QxXlMNGT1xWy)^qSJGQF1rZKQ82%3eoi(jS&#p!DkxkxOq3d@pD;iGeU{MLgvG<_m6h{`piDqt$qE*~R6vw1_ug+pOlW!+$rTft-50o)@XvznP@Cx_k-_)6>pgJL+;tobi3(?8'
    '9SmWMU2~41-Lr7}mT;**g=*TBN3$j@j6l0i1QT7LJ;BhkpYyDX#A=xH;P{y_wv=GUd8<5(V`{ZRonwg~j~S{T3L^&hP3Jq0Ix?nKjFH;JmWOgvMTiEtCx-uYAQ%ahSHU$<tCHnvECO{)P5lKXEbh;u'
    '1H1;JUZrT|P<92Io=PW5Y&di7QjOXs4Ix0Rc5#(1w4e)_UR0A=BB0v?T3C5lcUB0gcC>YqD9OTe-2sY#D|rC16>h-aK3JtA=KmRf4lc4VOVsN5IN*H4)ua_uyPE6=l9K!TiZjoAYpBFoC2rPTCCe`h'
    'XFPUaeWG$Zd4`hl?Z4A@JC0HTU;?G_6YqG%UkiOd8mW98+zvna9FTXeOJh^Gy#(lZ!2=<0ch?dJCe6!Gv?rXPIZtitB3Cq5(|t>h^h>tld}{!c?IGliox?~(Zm|tdc5F3V1`HYpaBQ$`JB`8%f=POb'
    '!{;`L$2w9vW8Qx+$)cv=^^yf2A5`sci)c>7UysGRy7+4ll-ppi%=`Zl+{Rhf=(IupcEi^}8OWNTaL76CmcJA2$JycztI+dkagfq9le!mSaUd|{=+H0)*iYk0=1<;v{3!LCQ%PAJf#6#uIKrpehsn4%'
    '@1zzsFN~Siyr=}?tU^q-h-u825cx>BM030Z&2v;ESexxEr%z48dUF}W;Uxc{O!xDriTKmls!#Cg-$stqrPYkoc6m>sGs)eS%=KKM3zo%1lT2*K3=^vXo5=iWJ<~1>3yaBq#6_<<9(FJhL;2u`V%4yD'
    '#q`D@2TQ|1unQnla-!JVeBZ1=TJj3n5=%0Vy}Z@wVtv|3z1t#-u9E|d(Q3^L)0_yc|1Prh0m6GwT%6QUdpR&-)Ox}zClvUWnzNP!0igY&T@=GKMiX2856-2K%2^D+$y16-fK;ZYhWw>#gw$M=MACo9'
    '$YK5g%3nT!TmeQ-H@oIv(nC`nX(q;I(A>r9nCUNDGJ>mcev=+gO?ZPHjhI$NtyeT*Z<L71hJv19h9(o<0wN`xn6Mue3HYHOt#nTVg(j^=%sGOlY>hTblcnxXm|D=CK&=`{?*U_g7uw}FDB@0t5~sK%'
    '#8g~O9@qAxhex3>1s#TfWKdY+xDlBZu@-4s0F0t#dP;0G!%vc$SX`AK7(Z51x!<1pQ@5_)%B14xhY3`OGyP)K7zMK2wIjcq9dlO0%;c~KYvi!aP<kBl&3XW4Lv|%2*gZ3#8sdK0Q{?<Gaj+IT@#pzi'
    'oG!*m+=M=^P|Y`i&2zTm(rp62-4z+Ywb7O~xU+1Hr2T{~l+zp^pL7i&TqWxDk8PoXl{0?lfF37jH^~etzspI8M7x|2*XQd{cFLbqgJL>IO(&ki^N@om`f#d$w=WV*9czG~BU+~s0$b`5f~nMEr0Gk0'
    'v0^K9ZKPTrwoi05^J;uJ8~Zh=F&5TP$NYQv0Ijp?6T&t9tDc9&$5tQG9`|N3iFPa4AColr*C;jR1Rs9^X+G=D1ulg{Fy#@Y8Hyjfxc2g!U%YN!LH+F^=Dh8+e_kgISCQ|Xcu*zH+yoQ65vdz6OB02)'
    'alSdcwyjk&Df-LVh2>x%<a^Sg1`Q@-;Y3kbx?A9-9FS5+=g)CSNPMd9ZaO1eGu0vESeBqDs<4i&uZuy@;D7iIRICESYGB%e(Hjpc@wqBxc7>Y<Jd~!yZT+YI^UWvJ`ZEN6HvXYYPy^!S=KMRl+xbRJ'
    'y|Q)J$+<#Z?ax6qkZK#0)nH<sq`zlv*PoSy+ErAJ5rjCQ;W3?fEO(@n?hWGi(q=>s9knIGuBJEzAFK1*^nkycesu99SQ3{Lkn<JNLkiVN@QIpH{Iu{!TPkY?KPY@;!rLbB6BamKXQk0rET+rvkvVI!'
    'e5p^!OF=;^ng|z`TgJMdM<@87wUbx`eGd7*jRTI8Ty~<D0w$04x`>d~giEi4l#lG~(ky_e6E{n9F+QKH!I~z&<C#I*wc~rZW3-2!KG<st#o;AU%D0Fg?$G=85HSsi<qz&|2`9HovoNPKafaaxf#aJs'
    '&1RemS1~Gt#>~Y-27AJ{`e1j6;z55K_bvovy#)J^^?q<dnaOpnVgIyWYZshHZCzBx(9Uv3>u-4X-&-w%yJ^cE%fgzfpl>~~SrP=e52Syb1MxnFDy(jNnBI0Ke%1pR;#+1DD8e9oQ=!8O;^IQbZ$)j1'
    'xlQFu4^9lxal;&RaS2s-8(J4VK*&`ctSIm`05fY}nZ#XE7x^G_wS90^`*?g-dJx1kdV*<$yM3IeLC0wDglVq$0c*==1g~qDUJDlC-M_lmNB5)ME82qP17Na3O~mm*)6rw5A&tut%EN}`N~5ekq-h*L'
    '?if4s1nw?%+hT$lWNBck%_sD<EER6gg-J<MX_`n6U`kH8dYg!}mDg=iVO_HdWKprB@z^BsjN5a?j@c6SqA4>;5a&sD7=um6p;=PLF*`V{9?5Nz=X>G$UrECgdTYYlTj-^q(lt$O>GT?1tJ?`@6Wbq$'
    '0qa534`;f>3m*T-U3%cP63vb@$A}l1(Y&SVM^pHf==heU%At`u)Jw2IU&;MXvI}CzBd7%gjiNc+bUe`T9QNQty_>sm>Gq}#uTlDq>L5IQqED`IH{>Q(btwOclUk@DN1V{F{dCNfmo!c=j1_ndZo?)h'
    '1Ci>Yd(u0?gj<r?Lzd@^ey(zWc0$NQw<lOY-_`fCKQ(neo0OjFBl?;|2PT*cv_l_Dt2_d;7cHYDkpQ_ajl3aon;R%7hQZbbG`rDScB;`Gcz5R)2qnkkG`kbdJd;w`@$kqKeY54N`{xWFbgpU=PgWT>'
    'J6(%2#tIOxk#;%cYj*c<@M5{dZPFFFKXgNIKIDLVSqZ|Wam}dRr?*`XNU`Y=_W`e1ua?*?gGM)O1iO$o+0_o2G$r&wm{$?lD6vBgzbdaa)kB-alNJNT9>j(CZi}E~7m1`0W*G^dwB)>SG&2Mg|B~cr'
    '3CWY~rtK${z9ab`hqV`IPA5>S0XQr1Cu8VpH4H@MK!(_e@#7a6xN=R<bn2T%-U?DXqfPSgsPOir7O_t%Jq{|oo=R9pz@UK&bO;pUZcGjP<=0Ym{)|-DOHwlf{Hqf86u}_#u@JfrHF;bT123?ps4}D8'
    'bm{t2M5rO^kpgFUb56QHy`9_bg%5b+sRSW+pXc~SIgE?|wD%J;DQ9CAGPwb6Z4ysFwDoPE1Cnw&!`HlS%&xjKu4x;&NMyqnT!%23;S<IIM_6a~paUxs)O-7P96iCup*vm|8guulzumiy?=}7yNHSwv'
    'D7Y>7427^$|A%OFXzhW-fkpGH;HF~`3i9~D{&js!JM}Ar3$e-aRC5vnG%k~%4u*E`ehL>rl|{h@6i_cxBu1K*k-E-~xJrHJ=fg%4fB;C?NMb0N7zV7ek}dk(s|)ip4&j$h@%jQm#$!D!`WYyn4v*sD'
    'Bj`rL@@sx%i#C^h)Xsx52Xh4yZz^3ZM_i-}!xZUYcMvDNoOTe_q?N?9pg$q}GrHHZBRfIpucXlMlqfOgvL^((UDm@bSq(uZY(b!*6_Hh%R35J>LiIiAN|ub{>Hma(LvPUi@^FulxAh6pX{8B?JgP~('
    'Xur;$?@r$jd(I3JqfR@^jLaQW*PnT)owU0r@moyHFme3D$oki~uDxPRH((cEYfOJE?8PT572}sMxxG28IkEL>ni-WiUF+b03@ni{Xtg@f1B>_>b3Oy*`>j850XRph6up&H-3m8P-+LzCd0?i(Sf*N-'
    's?=mx51WrJaRSkE(}f_fPTsSFm_<p94>liBtk&SHDFX!=HK6SOwm=YkyfyjilF>S%LU-(jW_wv}8f5qJ(*rrMQ;jx3`)*158JrUjhQDwSyZw}HM9h4sQ7`;bX;IrSAeiB%%*W-ePgp~}{94AXuf{2z'
    '?Zkq+zVG8UenLow#Jb59h%sE;K}7$d%%}g#>aG10U?5biM?7OTB0$o&JTfe~XhcUNc(;bfo*$<bR&tsb?^I*uGr($0v5U+@;u&JA*(F!5QNfI4kZu3Rc>Q;<5SI4xRu6A}6bVyfEOc)#ZAgQ+SDj3I'
    'A3C_)Y*IwM54!k>6=?1*V`x(xMUS=Dp|f*IK$CqVCJv1r#RqcB0<XtS=yxDA2lh4#Re=G(s<8SUBv4P~ZZ(u;TJ)?Dt9i*ZFiE=FtLYw(UXZwjiMx*=lgaTq3jMmD{~#E@^l9G6bn*J7h1!+_DzCQw'
    'h~TAv_}4nY_y%5iVVz6-{>riqjag-48I(edEdiUi2&wgYiR^$K_)rg?20o54u)=~J_9idq85#mvcP$){%8l7!m>$AjbW8@t6AkD)V1phcFp=n2G(qx$XgOnnP)vO2pjcbTl#@}2?)xGXi=$3P?Q(Ys'
    'hET#@dbCO9N$zrCiP$0za0nzKN<HJsR7Ik6XyoyvrsE`tOPjh;l1~kVo3RSs{O>r;5SG<|RUQtx+ySn_4fjNHoYz%KM(V7hj>6^!&UD2}A&jN*4^C-=_V(>E)?2d10PeD6oy&#;=7*@#r-vDFRDMz@'
    'T;WFptEEw=Fk?JI(_%>Pt8%y+Qq$^VNsFc9V90?JCi7^ZJ;UrJe+6X*{17S*LmzO1CupDf-2N_VFC`3jEi*i7_<wiV*NgfUQqP*frWaTSSXd|gZoJ3&d*A(uQs!7YydxGSQfQC3X6Sb@NomB`n~DX~'
    '0IBIr-5ht&$>(pQ`Wz(Z*F%>1OTG<nSL+$WuJM%z%_VM6>$FH9YTU29&Hb+Ex9P50iZGI)gv}mp$KAfa%eZJ}hDfRZmX-5qddFzN9z&a#O9)f(*P(=8kFd}Xk9(DL%>%!G?WJ>%YXSVY*8d(SvMc~D'
    'ji>#)XXP8MoMACJSM<q`XlF-y<M{i%vA#3JYGg1(NmkQDco3n(6bRY~2+F@+>AN=b`_DF-QfGF!L=IV0QkssYu7hD4T4%`EDLoW3uqisMa+%%(uc;-cE9&4JdfZ#~RXE=_eW@Gb!DTCqM@Gy<)-`|J'
    'XWciLTE{~}*6$16&+tt;Ym=$(W`z;HFYB|1{QD5!kv>kR{XLdvXW8N&<4|>3|N7+GXXvh`yn@+&yq}zF@9();i-sVUqfZ*Ach<FPIM_J}!?mokG1jq~FSL||v}Ap{1oN39W@SG$D4bh~ygJC&YvB+z'
    'eyEQIN)9{y9=>-lkn*B?F!CpPdDQ@r;6??uYQeWV0nnzg1@r4pK-MP+R`Nh;sYl-uvWB-`3)dve)1E-@1JS6z8q47P$xfv>U5FW$<mEcyvj-?ZZ>7jju_Oe%G-p(d;4=0gLmnjSBL1<%ruJ|G3L@I3'
    '738fb51IIG_{eec`o_TvysP11kyXJMRkn&RCez3NvnTo9c}j{hBXiXvFY&ct2Mw{_n#w%jR6xcGENSeKgx<6x4X-gaJbO^EHjHm*lGEWCJ@w4hAy#c;y#XUiO%{oDO(ZNt7E%jpOqa(t^xv?C88R<%'
    'U(_Mz1r=lyBc`p?Q5vnj?Mbr*kRiRs<EmWH?X)-$mQR~m6w)o)yb`!QMPq2Nv5a#Ufd9?CKeTN3BY~V+KC8^{gTt9g9&pI2nPE|{v7b^H8tp3_ob`R6_yk=|v;V{-7$E?+J=CS5?`N__@Pl^nz_((i'
    'UWNVQSUI#x-?vc1M*{d>u&_Pa(cs2Q-rxyul0{~ydlcdDZtkkEDf??MWJbN<N}G#+g45uS6Fe3HVAOC^4URWP`v}sO6JbY?&6|7+I^E1Vp<|##X>!f&a^|Tz8-H5+9q?>n$qOjJK)PGR&isdJ7>u3N'
    '@%q4|4%zD5CfM5!CW#~0q|<xJx+Y4@&)}A$r=)@$(fmrb`&4J5ZuoDEpmo$3MU0=Zk`&5Dj|s+>!?_33hZ-HnguMzoiGi(!p8EJ4hG`LmhmkQ^e-Z`pjCNj5#}WqVMDRB8wu4Gp1?ZUylqGYsB?^u#'
    '%*{a-0ymB0Y#VY$^INtVdjRRqJ?Rg9t~4#Wt0gCsfsnJJ9tI=<>s){L`}BAXy?w&fK+th3ouWttOuVfD)?h+L#Cp%*u(NTW(m{5z7kJx!!f}2z_yr>^zhw>T=i?9i@#D#$0~@-eCL(f!wM_$d<;B3S'
    'eP4Cls3IlI@cferJ~)5`vAl&ear_h6*nb=jR}9ig?qnNnVFb0P!Sg+Fgt<vIZW#Vgi^dIdPOQPN9In8e@&P3Qy~IHY>4sou#XnRhPKx?W?^GI$+<pZSpx=C{V#<PP3dok{hl_fGcd6W6BB(t`nwC5g'
    '<-Jz<xoQNVuE?{SsrF(Yh}Jcfrak8W=33SFNHw<f_rH=}3%m`;7=sBT*^uoiNZmVOXhY_lRjTZyia|f!JzUs%S{Sy_=Zhc|wZ%0cz9?Q5XfmEe=y+=~sKoKH0}3~4b*%?B&X2pJD&C1q<{lM(zp7uu'
    '^;f6VzdWEn6O1{NW2i;J-MD~ia*Q1^pdke}7MaTWrrRuj)Jkcro!`d7`~6L+BRxEMt435M-^2ME>}eT>K>ncfiKcIbMJWi8BDpjNlNwGrYCmp%nl=y|9YLU$j$^S09{}j6qERT4<06;X0jMrwzVPF4'
    'O#kBU3Y_;W1u`L+9U9N22XB(<GUyL(VBXeSc5NgxnyfuBe7-+e5lg0;vJmq5TOcFCBrP~Lla$!T5X0{le0A-Iz3sLeUBx!#j=p`{Brrtue$vN;o<&r$xjR+OmOdfptUsHG0`Gg`w4_kY8K#WoXJ1Mw'
    '>h)@1qbu%dEa(gdM`wtJq@;S<BpAF=NAiNEJE<MClLzNi!-Qq}!2t!9%n?Tt;e!+*Z2`xmTC<0n3f1vCG~OZ7LULnzXT-^Jv>Iiqh}_BE=%p729>r7(zu}R=xn%kA_L}j1mO@u{+MQ)Z)g%2P@m`Zr'
    '#0w$9e!QucKYojRD?i?<Uw7tgY^*$w-h)v95fwwe8)k8fbuq|vVZ{6b*jyeY<+W3JI?TK#o6#yhVRJ_p2caQ4A8-V49|6&BmKTs@4n58o+0PM?kI-}{gC_>7jrJ!H?%|svydx=XtSLkJkfm)$#oUlg'
    'iPbpZh!ZM7jP|@3Rs;xgEKoednV@s%IDlmjOzvQK=k;W#KwxPv0W;jB9w^F*>i05!P4uW&h_s7LUtCLd`>w`uOs7YELxpY$j~XfkP7wd-3u;O-HGArhBmN<ZB_~*y^_hYWlWmqa;oWnVoY&^P5?Gz$'
    '&^Es!NA<(vkflBxK)IQN(Y*j%u`4_A`%-TUTty6omGgMCx*KhY4$fP@=DwRN8Rjs4asd)*;q2oe;gprsc~W~N3OYxMmUXL9uI$8X@8s0SFu+twFyFa|&(iQaAcAA#Ah>~OkjZ@`QF%&|9KSgSTfFcV'
    'lK`1=_LR7ovXM}Lrs(DwLI4n|wZymFYlC`nuoKI=r|YyS_-x^9Y&(-qw_0t04l9fSnHyeFC*q&2MRKfhuqF-9^v<BwpLp33H=-g?k=1&wQQnT6Dy~=#zEi?IeC&=CI2Kqt5&k#r4B=+N;UmJTBTS=f'
    'epMfmkr(=GN@U(n9ZZU0L#D`3rozJOICG+rT47+8u85bWI%-LFPt()M>72uDO^M4^<Xf}2D_)rQ(0>E*87FF5bmqDYohsIrV~@6Stu~>7Mk9FRo>b)13_?id31u8*BBQe)zZpoi(THU+-uooqlL~l|'
    'Qm+A`hP$yCE*Ahq58-15860o=e}DV;SO4s>&Tj|>9%=%#GX<@^l2>(_l3xS@^J46_3Kb~ym@~jF{vYR&5eFFj3jq$}fAcRbuHDJd$+?!sJ-vh>iR?C)2)s0u0IF4=6P&PQWYMus4X8pB?lzgi2NVz>'
    '_oPEfqrsOw6R=Rha&JU%o)gd82vqmkk8FYcKR|dM%qp%#=;V3X0DPL`enqM4SRM-;#>&;v9?hK^4&CDa0@V5t!t3yhdod5O;fLCccr9>x;(U4`HTP>Yym^7aj~7M8Ts8;ItSaz955-R2<PP;m;z$Q1'
    'w&Znh4V38$^V_NZ2Ld^tO7Ikzu%|y#vn?+FiKha_FB_qn43x3Tk;{~W`v8C7&~d*L>|s0`ofApE?vc~XQc@<ZJM(#xjjoAOZb8R*;l9am9SeJ3sv>I0;@%(ayVMg#IbKO3m*gsX@z;u(RU=7gQcXjS'
    '8OnT6ewAS^SH6)|Cr~xfoHhh6HX|W<iznQ840i!GE#Vs_l73tMogKali_<JBr*44Y+hFQrk>E8$HOtJs9K5n*q8u302`^X0pE@4!Qd3&!UbYf<&|1n7#(wDiPG!i6FTbX3PVo>W1xm_)N(sWol+X2J'
    '%iE%#RA=CGw1E!o*JoP2$iHdGOG&2$?iqXLJ8#OzsS)@zP~7_fA#7ASQV`#j62ovSYoa%4+|(FnTM|PwgGDQ`msS{u?M#eYL?bAPV{IbC&(1t|Iuz^(gX)QZ9i#aOV?IA_mSnO|Z7>FJvzN+NJs(x^'
    'MaPB9fBcF|Zmi)T4GDGm$&qajiOj4<4L78#q|Js{LzKV>x{GIw)1jK|eZq2l)BSTl-a}3)jFn*}kN^}r5^Foq2}=QqPFC@wltXT?H_@hS+N|1C<T<VAiytGKTehKqsr0>FE~5rT2vARdDuYo$lU`15'
    '^P_Rd7k)y)G<k|GA3eDa(kC7U_dFQK(!tgp0Ifir^O~q|CMQ)!Pqc?&_Y?#g35Fz^(MC;&%aTfT<Dgb{^i-_Jas`eovsq;yEX<muUMHK0jBsayId_oU&aYbu={7|<kZRjog4PS$0y8)fl^8ObB_=qH'
    'O(N0!JVm0pB_)pBDJq^>AX<Y5O_iF$l2={Cw%dLpF205P#*SdA9qwEGhZaP2asBz$Dl`kZL;ie}U+{GVoW?LTvu8y0pw@e8VBI6XO|dn~<--s7UT!JXM+RzLB$2lUAFf2MTv*M}4lpJ>vI;{7ZB#1&'
    '7O%f+vu1nxDN7UiFGgCU#?rK2sfo}ZsQ!)^T53!zHmOQF!wxy;R@b|wv{_jw89K}I55-6ZXm8CKtrpfWBdDu8amp-=fl;b0Iv!&JE!MQrX@uHNayt(RB}KD~5>Yl=COX)wM^Z&;256OYl{eY;Lf6Ty'
    '0%*tLugV*62~ky8dK3025}2IT7E6boiRQ`|oy2j(fSpl<l04hOYKLS+Q_H>iIGNPvW-Q?cy36$>zw6D0#}`PGJkchBN;ne?HW<#W26JeHM%K^_b@c<CZs6ExjaH+c(d0DkD$efac21Lz#V{ZPq6?_6'
    '`A$8eKCnlqhYvcyps38WS{S?!ycc#GGYTKbubFE13+4nHJ@)`Uv*21p7CKlTE=PHhWNjPFfbkfUPrGC3hq?3>jl4l^Qde}XBc*r_nNJ=-^faUC;Vse_!xiPHvCcvId?lZs-(-7Zs@Q0~lj~zsbf+^Y'
    '3!ExuxI=;o*yxNDlU!D%#}Pio`M8socvR&XQEBZU%}V?{!K|Vqc!+*|sR1QAGR+Vze?^}s_sSi)EklNBsN@iw<2ThknNdc;s|E=5U_hYybqqBZVge=&{g-?OH}1cT`0vJJgBefYgmnPmj+}dZPKpRT'
    'X%tLS=Yo9PinOXll9{d!qz7I`JJ3#&;|&04vQZnP;Ih>gv1CRINx5Q`^R4uli<?@qdR^HcUY-1i5nd1dw|q0j+f{IyBAT-cr6FLasQrpli&}}Iwa{dLvndka^dH#D7MFFadbE{Hh-J7!OW+=QN}6+2'
    '9hD_ciI%1Y;b{|Q`QI$4wNG$6=0Xg#Kcv#SR72H2og3u-LWMgf;|N~L(!8_YFx%SL{9%L1NXl37vnEO@#T&tHtwc0i7_};NmP~M(JKkXt&&|c+o<O-(x+YDW_(XSyq7xy5-+>zpS#r;?=#pfhkyp#|'
    '&zW&nNK>9naW|b?hrws2M2-gVieyoSYHR93DA_s@Zaz82VI-b#b6TBmprBB0H5^ckEg9`HVxz<qi18ScN6^zX1K3be3}TRoQ#UqBCmG02I?v5y@kkpg1%9%SL+VLQQ_O=XvF%0==-_yv4>=&<W>gU6'
    '%(TnffN*#yNNm%H{>Zs96bU4qw5OA)Jy;=P!W{0&4kMczwE}}JbS!8Z5>!Dwz?LR9Te(%&U@uJtWE_eO7B(M_1g%N>&o{7aBNHhZM~TADn>?ZUZCOP~LiA2t2)d?k4FzPRnWm8~^>jN*LkY)9_zkYa'
    'd}zsEag*xI4=x=hAQ<N_$`@mZwaI#;lFo667Cc+h4n{w%%$cM9a^cWAfsxM?gdHJfBD*tSJ(D_z4*Qy$y(aLAW4%bwkfn?zrw&``8G5pP4>IhqRwk89O=LXTMO(l-xUz|-DchWtX(uO4r6-9NZwtN0'
    'Oi3J5j>{v$FxZl`5TdfjUZGoOZ$$ZGjXcfYFuRV!vT*@(5?y$H_3-GdGI=*>DBrvTrD)-<0qA+sw;PfL<zVxPJ^B8@yBXA~*0SYwS2K<QG$|<Q<MYYcc%0<46atg;Oxa{G^AgXOP)g$o?#qAsDM$C~'
    'Cf7m}z1K%fJ$c0TKq({H-oeEa-Xlx804d+^lk@|4sw0%1F@S>}hPWI;t{^&E@PZCTOs_<i*3vUp#i%r>Y5fMB%-N))uPLHH{cAGlo#8b_z&)8t$uZV~>tOjYdXq=+)c2@pm_(B!^0t$A0TK*juWUa<'
    'd$_Vg+%4AD-8Or=>l`BmSu~sU*LXnnHCimSjt@wS4D@+BzOW^HihJn^aTxzGxp?%SOrjJXnI7ex%xf4{V&TgIl%n6^qhE{3{cb2I?(c8AALRvxoUO3!`}^e;nx0G5V9$Z~WY!D}zmdTK=b`hV%8XV='
    'ty-&4bW*4QX&SimllEC2C*-qx7vrE?lK+1BDZEC^t%`KosOG#5^X3{6%ha%WlV_yOL3AYC#(gepixSrucuYf?5k|;WnSL{HyOz?URy0S8CsmCpXy@kCl?u}SaonB>%<YK;tSYhp9HK2kAG-?fmr{8~'
    'N+{lN{6q4_0e0kiwdtt%oAz<^VHP#7j<p$^o63~=s+@CU9$jI5=xCO&evnmEV8PF^U=DU@#k8Trf%(sE05)dbQ`neZw<}tFDRl8g=kV^xE=f?v@TLsSPs^#*vTN&fHDBN}*HA>mz2?x<jpARzIf%2n'
    '&p(Up#-pa^pl@lU7WJ$0MJm!btQ;dy67o1?kxid+u&|iu__7%;qP^YxM@UaaO+WGLR>GEtZ9CX#CAg|@k5xQ1a_)~H9Lt`kRL(?_kg3M0zxD_WKesA7`2g2cA<m%ertndk`xsN6nzZjgRT+Jp91#ZK'
    '8pvxp%^)lkxz(Y-#sTk6{;2EA>)fk<8mZRS)1{(9yWy-0t7vYqx)wD}PRHm0#NNZ|A+PHAXzw_e^<_xLmglEG7--Z-*yK$`YE`CUI3eFSH5<Sk@C0{=XbS^32R6J0`qgr34+qb{act6R{YH5eB@QHZ'
    'lJI?EHRQ)zF3g*L#7s0ZOz7nIvP4`w*=tM%;!4;ii}wCwhlzcIT0m_Uh?Adb%0~+xcz*&KYLEOIe&z?PoYXtqXB}v1@KF~WQhG$+6tQBAbmaCUhO4q1uUQ<vG_D7I=n3NkS=bQ4TAUFk^C+kqs=*3H'
    'xgwd3=>}{;L=)??&^B+z=SbAd8WL}&Wpu@#BT-`V2=;!1oO2f~z-WsWI-PWL5h4x=mwsm)RY<H`qsN#$vyJ}6$q69&56!5xThd4MFcas;ejyiGp_<mtWpI6bA$`QyL;`{;#&%CBB!|3gR{X>5L|*tR'
    'Ojuh|#;l&;wMa*_h*oCJ;qW+{7R+fE5N{}tY>+2H+xA9I?9S|yLT`Kzod-K@LA~0+aH+JSZzM~yTA7-O9-gn!fYicG9u^dk9qVN3(N|QtpDa47uJBUP53rEu=_vUZ5u%>WWs-rM%;n>;PBEbm6kzR#'
    'A#@#mw$mjllW3>~zlsKf+kNY(k8eGGKC{=4q1w*ZE%vry@NvSD`kJZi{y}DIRQA1Cb<#k8$n?HHg2Habd5U5i_Kxr(Y-C%E)GaN2uZf6<M$`y2EMu-<jf9}UE>>h6zb#xMabT?AT+NJ`Syv8W6uhG4'
    '_FpRd2opjTCldek0B&Z)bnPEuR+5co4H9N4B?&Z4?Xn!G2T2&t1MovoNFW_qX^KXI3LY;S%XY;;jig3oB$}8c;mt4-Rj?@K{;g@}38PJoj>BoNC-K4E8(QM4!QkIk6vJ=~Yhmm%*!z`irdmbB={~eb'
    ';efzh(t)xfoi2?kf`~0AnwF6SO9HbdzGqmw)d<Sc)jZm3_K$54&wtpz_MqIIaBgR)mv}8n!`8#wr)hQ~aR~ols8OWs%UyPj7FSqn4MNH0OsdAQOP+yH!muV?!jQA<b;1P&zo9Np^iIkRf)OLq$57D2'
    'jKmwR&?2K-qalSYPV9YHZmi%J3(Cp(HpGFFXI7nvJwdSU^pG6#sw9hiLb64S;e|vJ+2~*$SY_5|1<OH=D<5Ekl;faDBPFwm<UirDQzMTZy~GgDc+w1gGMW%vcN7u;9*~1VA%8_T*-}+{<b4Xg!&bs='
    '6BR(*r^aD+OYyLs$+c*vVV=z)90`A59>Vd`FLTN1W7ZN05Qi7&%{>@cJ<(A(hD1INl`ZtAW?b3f2gG3PLQqGck)0#HchfClQnm_%iTm?R?UfL_qRsPf_`<7&TE*qS5K}r*_T>uWU=Z2|$piOTOZkCI'
    '>L{AObmArBnQ5Nc5z#EYm$mSB4X;^Vk{RSIuO(HdE-5VQl4)ASe6P^zv@lVlkx*YBGPdneFfi<$ADVKC%VF7_3Z370q+tT-+D42s$VDCq>D%-OK9V%Bjxw%e5TZ`ZsV0e41carY4t~{ukCR1*$2ceP'
    'ZEB%!E{|ek0MeABnxl`68{r5-^;M2`dV{zN)pg0L>%m=aPQXpFKd>_1&f{*7n+5y}GRexFYC40LYSK%D{|dSOReE)v<Xsj%&x5S5yU#IQ{x7I}m+zadcGwFH7^^md76-Pu=NVz(%F3uP_sGFN29H%n'
    'WFALrag{j&Hdhe85WaEneyeq=*6wR6R;fpZ)_yw42%UyGMsG3@q7du=8Vybeasr6Nc7k~wk{dDneA|TYHd@4nPK5(i@R^aA43;r%f|nL(L`;Bqh7X?{$ub)x49%bPFwZA=%8fZ>R9ZBF5Sub$-*5rQ'
    '6_O9JJ*9Rn@l~WuhMO(OnLSMBD`$TtGHj(SS6_QLh|{=9;kqRy6%PuSQ<QU%m7fG#TaHJzWX)o!Fxg4!=9)%80^xqrh^>l18DYUwGxjalTEqEILu$>;^-0Q4Gccc#^uaC61R3}j!<`mKZx6cFiPS}U'
    'WF)Hdpb%FfRCJ23PxkAws3++uNKV7_ZNC4oKSnYQz>PNu!s0Odxv_sk$mQmfbLmdZAT^vH%6ucz#U{8ZN`Q-R$Oa^B9Fylui>Mu!eZQdf%b{byCu$?3X+S|Rg7va_*(##;TDW;8lp~CRMnpQE@T#N&'
    'iaTgaPRo^4*G0z*jrwS*Gr|m_#w9y3Eqx*FgO)DMn#0Ftlj5XI%|(`2e~2_{$X@s`C=)s@Hi4<C8y85G8*T<uy8G%V^mcVD>&8tb;868UvLfTg(a&$$CW1q&VPy-QO&6uGCr1zFfv#l2KccnL9Lwsj'
    '*^bIGK#f+VAq*u!`cw*7Vr$tIDgtkcH#YAn%9IOq+-}l3>ttA57<<eSliZfKPVT5FVtwn=4AI*st(M;v_o@aA-a>_!R0JlusI;IEj5WU$%3LvJplw(&bT8BoA3VQjLkxJig}-6!#v5vU0H_7^!N$!S'
    '-aq$jOF!Nb4e)wC=Lj^N3OUNlj~EZJwTkRRFvt2MyS)aE!%W(8zAia1B?t@N6HY#S7~>mTHZa%R@~kipW-(S^@cSwx>!n!Vm{kA|Tx((mP#_3x<KcPu6Y(n*0PMEvLl-dCx|mGKv<L=^X_#4Q1OVck'
    '5T8MIKcK&rvIj7ql|~(|E6;j}#2u`V8C^tYI;Y(|;E-a4r!0vNaYTg-B$6S8wQ__$c{XiXwiZoD7JCEQjK!=UHXYn1Pt5%n4GRYbVim-ALK-J;#k@i&20P7f#Gu*1keRqYU5O+2c>6m)$7l1rY`}g%'
    'M>niO<vWUw2^?S!+mH`=XgPht+yI(Wn#d0KX!63;ESYU~I$w6!Xt~Kp*R#A}Pyut_fedxqVFzN+hImX_Rh($WnZfBRbln6Gl_Y6w+B(=97*`SxKtj~rApJ?}7~>4c;~nHx++w2*SclrZiG}?3NVh)_'
    '$>Vg|toR!BDEsMIckbZGVIF`9G0_BI#V8VSY$fV2pJ(Ej5nCX^X1*^J{|;~w?my;J3inY4WDl40Cy&Aj?=|f?uk#uOq;CLAM&(DaWKBeC>E|=6kat(l8iNHj<D@-dM<q?sh35AWP|JEp#4*WY+oK2~'
    'v`8h=dI;*ACsAlkCoGd=txCGpqdqQ-6vAFz3yt7o+G`0N4i+7Ggf04<oaYXBWW-^T%wb=8T@PJBnRP0f#3<Ik&TdD`Ou6JDzs{$pIK<C~WX(?<uxiDiAw(@{Bn-24JGubhru+BHt9%7at2L6>9fC>7'
    'HhEIWwz|JnF5Iwb5H}<`Eiu84hx|RCGfDZ{hSm>J{{~kNqenLlao9cW2UdwN@VEpR`MzTe$vEl~AyO;Zqqh{4C8?qbI$Gq;7(;dZS>2F0*EkWZl59V5VnniO?L=w7bD5eeP7O^q#@i*4R^KM8ra~m8'
    '2^^Zqjdg_?q19-iPVz#R13{P5^~kOPq-HC2riIG5`o(J0Q?;<~0f09^XPt@Zf(^|E{D@()yOA+dg#uex%ME5Li|`x7BvarIG$mEa`pW*o8{bA5(?n=Fcs5sF)szCy*;RXjKC19iOPd!Tsh*jGiMKmr'
    '2dm)#*z{8+g&8Dr(N5#Q@|={@(W3zE(W7OCUrUpgFjVJk!AvPQqDOQJcSg<#7!p9Rm~s^a?Rmt$9fX1gy`D%b2C=&5JY4emPxK_ddvnqz>GjZq^)d<0Z@G;SS+|(BHtxqYQPcc*;~2gsO#p%+!_UD&'
    '6u;Rm9<s?bqHiexe5XJt3)yh!)<#+ZE9$)#ly&NA==Rka10ZTmSG-XOxSRA-&Ilwo)j6{Whk`A_{Sn08TclbTr!`Q*G=#CcDPiStPb26ek3>E6RvB!7z77`C?@+r&QWpFjyt=J&l6Y%oR1f+9oM(kh'
    ';gB46ZPAr-xFSsrc~u5;sZO`E2KkYbD5}RyycOq;#I26n;_6k$-BIN>xYHuctvr&)Mwq(x^An13mnxmVBd>pE!^@5vXVz;`xS=%O<keLtHTQ^*DiAb=5n%hV<k9G62EJk0<Ht@2Figz%cM2w`nN<Q;'
    'fI4(0oWN3oZE9lFKmb$8(On8j6#E`pJGM`v>pA_zD!kYilwS8%9hWw*;4DrJdFi2x)_T%!({3?yc`U74*rD>^!+*f(^zUbDzXe5`QQW4e_a?x;V%G3IfZtnOt>ssTyefP*)|3I#`CfhA%BV~GS*ib{'
    'H38t)@%`{#_oHwhLG0;ZX!vI?Ty6|in<tU|nArJhzRTmfDJ4mS!X6A4`1C4|#*$`C)%(oJDH;ZDsA$-n6HTPYT^8&#iHBd3zF=dO40%mr>Xdj%XQCcll+11H*)d^KID?X8C)#_>RLK6+AA)*M5rgxI'
    'ZX5o}U4zz<BuPVIDlKA>@>#&IFf<*W@nEhWa?(i3d!F4k(_={oloDjK6oBN{lKwz52u72Kxe>LYM`=~=pootVub60vF9I_`rwBx9(tLGsvgW{+9r|-`j$|V#!{FLrAZ*jvP77@!8W9NhP`~B&jD_W-'
    'FJu^@L-ip?!HWdigvR!s4o&8;6q1s<8biKHcWwfbj+7KW`vT_}ycLd+y2KmegOjHrNb(^f`o^r!#RO0i_h{`Km=(1Al5Ha`f%ii`MU}-eff9^<&G*p79kVfh@eSV^v=(5AOd0H!fBe}R{A6j9(Hy0A'
    'kCvlY1{zu|B&=doD;L~@S$zEguhg)M%`<g*4#Q;>P#6Ybbi1Eem!$4BGRGD#gn#(`tF7#bH5azeEuQ$HFo+=DQ(@c5bi-YT?bk@No)wC<C2iQdW#WY@am06?!K~Ujx}H7=AWx{g#3aUm<h@FMq0(Sc'
    '3&;?xMsw{QvepXd+`rxC6H9V}k?o_mHNiqP5DpC@6>Tt-n*Lf0F1XW`AXZpcdQKEGU`e7$4r6Op<#K_wLL&Bzn2JNZTFIm=q>X7@^%1{kz`)|<B%m(l)JzBW!cjb!I0$jpM2oo~Biam!F_gzX0Rzl9'
    '!a}uC|KOH3QUSII7O&`tr|#?xnbu_NWxf^iqpUNvp+#m&ihyCMnAGfxZG8uLS=k!bXD8b^keo^c8d>&*pFyD9kK7?oG-mQ6ej@>;rZRWa5@$T>3NSeGkQ~L4YWxIGVOi`6cW;_)PfQGsGGl=%gZTzV'
    'duIzY;1z(>*hQ|(go4Z%cs8HVST_dNuAC1+2%*quuE68AbAJ=0De-`9ajlZoM-L_5Ybr2j%0h^wgb|d0Dk@t`+|Qb(*5&896iWF!gCDsbmN9u(BM^~}a=@%~mQc(T@+s#!W8ApW^M7?_|9?w8{oekI'
    'vYw~e|BF)N|DK`xy+QfD%j)dN+!PH`yZ&p6`FBhHPD8uw_+8eIPXSa;VdH7ZDYc3M!=I@|2JJOTOTN!LQ8UXSfMDKw63#SJ(QDx_1AlzT<eh@kB4os<?^KCwqU?8%5NVM!(!$Ut9C2%^pS_zmnr}}A'
    'l418@a0KC}7Qx8SnY+@kLgw6c%Vts$^%%XRdU`6j4kP)Pl!PPQ33lLN2GJ(@o|-2Cn>^2!p5mly7r`|-BP{J0gCfQ|U%+ad^h(`+Mh5j5&dQA>osB(d(ScKO*%ha*F&xL}Lwg;zI-|c7!|kWfj5rI7'
    'lNBGhIU{vj7Al`I4YB*P=;~a?-2gyptU&!7*`#PqmaGkaaZEciBm~VM<+`2G3qd0`SHeIkuqv!w&qE9Rjm)*Flo;=QovTdRgsAqNjzNvAA3~xnacd^W;{$@DyI|`hX#=^E-ohMaJa724HRaAR{$r9j'
    '?iTlcPEv}sDb?*9of-q2HY*qKR((ho%&Ny_V`jmWZ!|F{@32r!eJB*f@BZyxbAIakKd*Q{I9sI|_#ti2l8OQbcn=_n5J_547Mn=)Qtnorv#M!^+_eX(#fCY9EFdf-nInzAc6eZ)A3{xu>LrmzvVm_V'
    'ox!Lw9oLprBX7+p9R$#HN8`yXG`MOsQGI^5VrwTD4&o~r&DQfcv`H<qQ-qgkM`s~BlZYvFZtW+9Ohz%{DTb-&3|eLAp`_)pWIlO*G#e}Ve}a?+x1AzJBZQzQYqZBdSxhy=o+A#(8lE9do+0|(&R3t2'
    '-mMve_?yC5ru;o#R;4uz%d{ZyY`no|!YO=je*b~gc4)*&_@f<sm!srETd8b?ZlT^fxguQQgNwn-pcdS}tcLyID4(Dg(hhA(hBLCQ`w*dYMnNwZ*W_Cb_#5i*j!+*qKu3X6tdJHQ3TfuG@U6XU0fFmi'
    '66dDSmb&e!9ibve>iDm1j65m4sIiqn#ZC_PC7d+LI^@`iJFpNy<{dx_wkOgM3R7o~pern~O@;^XAA3^Njkqof0G;j=QYdwFXlyXs`uGO7*tZ=FO(DUrbYaBYd9%$$veF=9{wKzBN@=iUwKhCWqOvo_'
    'CwCr%vG{^3+o0b!=GcB)*8P9sctP!?Krm}C#^_HC^HcO1hanP;q9JQ)I-N&<NMPrzzmrh3g8e>&BfeZ6P^<hIL2fe6jp3i-MT`wt2o{ciS5!H$b?uMrhAYev>h}gpGHYLRF=zjBZEVT2ct2{8dy;IH'
    'up#S-;xXk>BK>cZIlf9pWe7BxpTZBtOJX}xc`$CoVGvYe7zS45D_aRV;{u|DB&@f|S*OWEp(X#99+59_5W%iye~OYh+IO+al6v2o1S^(!P%4CLOe?1L^rA~?kvM?qq8#Hkrb3+^zR4SFa3WjD{F@9N'
    '3(mxXVSSN}@AuB%cNky7TA3x~Wtses=!(X(bugc-!B=Avqi%#16xBmJiXL4u;v2rV{n#;o(wZ6Fr@oGm%|ZGmlm-g0+@Jr)vU!C$laPUTpm45cU)y08V?C@KV&DbVSqtN5hofBwIOtdjCWPm7?~IL%'
    'P{rKG(5;P6ggk*yVuO4bbs3drwOi$Aqin^i{w~1QI+80^IMg*@PbSnridrOXmf!``(Kld?rV`51e6{6Fm+?r`V<`#Nzxj;dOTB>)&|~bj6XAnmvJyTnQ*0YjKzf>&LDQD4cZ~A;h?)y&M@@!}KLkoY'
    'f~+Q9jDnr8=932nsWw}@qF2Ea(hcwUb|cJy7yr3uryS1SHk$^$sPlPEFxH?=7^^3;iMvu=B924hxJz1(mmEzI>Y^S`DiH+pZo+X};W>$^@>};~(y|03aq}l=93!t8^>Ysg3W6YSI4P?<9HjF~0<{?B'
    'Q*jNaEbOcaCs&fHsS_FOYTvM6m0<&^g~{vy06x4q!1M&43h5iKx3-*0y%Sr+)?~`SmKZd{CZVWM3tS&2O<uzuV#f4wcAX@1*%cLt8?Id1jZTw;dXHth*N}7fBCGb8wK>`%1?`esuAq=j?O+wPwz1gq'
    'R8S*Vpe2dm<Rz{=6*ae=^jgAHO+@RkBv#Jc%Mk&$WR#N~7D#Z31c7k`%wHWhcPb3S`3ind^}Q&{q+EGf!yTcE9_%Ag=_t(ccs~p1miZx|cBgx7QZ>{=A>t$*QlaI<Fe2#l@910e>QGBg8EI&Iy=Uok'
    '4wzvA@drh$&vfsP(NQQS!n2bt^{CR{L1vsB=5Ly}*d*tohD9>Ur;$3S%Jjbuh;3xWO%tw+V@VzrgKZH^>Dlny=D~X*7o+V5K<T6&GYvenYpn2nB^~n}GKLXTV{l&->)|A70~YEE?nc5blg?r%*Pb*A'
    'SnykTXU-F!Y>rE6-{X|+lv~-)P&xvxhqOAA7=p5Q2K55+@0H%Q#!1|99QEWh+=9RNT2k4ZkWwyOmKFZ8lMiu=)H5AqBY1s?{OTc@eQU&4&Di_jEk?$Y4^Bx|_u?K1wx}tgg+VDi?Uf4OxzMUmcMNT6'
    'dh-_Zk;Em92}>jMHMl4o2knRyp=@=6*qs=oHF9Jlt4%2UqKidUsBaAcOb;Mq#h_*BY7XL~uq^Eor}*!)lJ((IviO3Lgt@uYVK<AsGgv^pl#@$VRJ?9(G(@!20yWO+r|TNoVdFR;J%1+KXDsYZrRCt1'
    'q~|z{7RJdY8F%)uG04o^RuGxS<I&;D{4Q?RaK@w>{SFq44jB#T42iks&Y5q6wZ0iFFGUjDC^x{<-%RG(kK9&^Xeo_xVwDyGXn#fEhsL}{$cG^pvokc#`-)29%8OW44Xm;zLW7UxbdZ+Lp%u+Drn8&f'
    'p>^t`faY}Z#;xPPFA)b;Ve|Fhhl79JmUTWyB}AJ6I{TB^DW^_BK#b2R0Zhsy&1f=j)EtSfWvYf^28T<WoRC_I2V!DF)eVBOcnI3_E8_X`aGGUE44$oWd*eDk9*~uyLb{W34abQ$l96MgU4G1AXMjf)'
    'f{D%{f+v(zCqf?Hsh%#>2t1`TOb({kk-|J=#=@8gdZSXwJ8tFC=eW19s>KH+KA$9-&3u>2f$D<m56*P!L577R@b{KqW54b-TPKVJTKIAq#;Hf4RS}#tfb>yueS&Y8e)D1$vt52w=*R5Gu-#hv*n>06'
    'Ny5s~;`}bk_cGr_*(s?|#A2|mCXF(N11X2`&oGbvu(2x=s%0cLd>5z;vFd<Lt&?mPN~2rV|Gh*Tmo`>v5Uj}Ol~h<chMFvrv;){_-n-DRlVdquLhmXt*E(}QB3kingo6IY^$Go=-+z6Egv{gPIsE<f'
    'xj#Hp^E)LboB(r^!Poe{;idPMvy;cf#tigr-0fh_aUZJh2A%s|Hq#oa;s<6>3){zb{sZLh!k8_4_X^7ao#wu1zv`^-Ma5N}X~O;YqJIUq-GbXnIJ%^;mmVr1{B1y46LvlCVxHBz!m+5c7H<iPVw(68'
    '1tvIQLe62#P?gfw10G3T`$;sJsyW<B<FOS4nUxyi#SPHO?*|=@J=r?R@Fc%^c<SzUMZt7cSqcX810TF1vxlFF48akmfR&yio!_}<Wg|^n{jS2!V$exPTZLShK>*-BQfa6i92iU-YcjT{x(Rx$mJDo4'
    'nytZ`$HIw{5Dcx$-<>2>$=}d|t5G9zA+j=dAW2>h&B#z4XyD&0&$_>uCap736=l7J9)*d4CWX!T$-x+8yweus@F|9Ec?(tf{BePVTyBu7Q`loJa$jm}YohiK$1)2Ok|3$;I4jL~>g1G$;DGNGUmFQ3'
    'F;nHi{v!iiKXzbYc{P!WmmaGb8vo3uF^l=SZeC9#SOaZBQ$=f!YHaa(m@btXwct-Bdg_o&2w2LU4#HtcO7-xVZsd$ORvW5$+vMt<^uY!Vf%lV)Zy<9W(#OSCA^%<23O3}Rb5a~;wp~i-WNYRMbHW5h'
    '%Xg-|yInnCK|<$?lFJEpIJBTehMbl(1=MX$O1#*9AE72j<0os%fOCcoQI{0ZA|XzV7*{5jB0Q^cM$F21KAT<=FA8tCAx$~huSCloptT*+=~0+AaZ4wSLohvUPmJQbik24qhQnxyPQP--8Gu@kzRw{c'
    'c?x%VC>1Fr_{<-K5m_AXgSmV!Z5Qr;4~gNc{R9T{@v}-(NC+$XV-hGsF9%{s41~=6m?r@$H=r;)Bvd<?Pn?bJ0n|e*uiL(p`718$@+G%Gp&tt@Q}&K(OX9MI(clVP9W?pnBT9_Im`N8j+AMQiG7%s?'
    '-6_+s!jo((?%4ac0v?r2r?YjLqykoB-Z+&@+*Q5Iu;^)Y>6-#;@Pkh0_^wm=7!{}NI0{}p3jK-PnuV^p&~>s2y5Az5Z(^b4)0xdvd4|jc&&8-iTu3$1YL_b*%|_H1M#@dX2S29%`)e8;KD85oMfd0G'
    'Ktgah0=%{@1uT)jUp-%p$~<S}0UFgBEMI!W2s!P}GgXC3mq_CLd&xfTH(x6t^B#m2gw8ES3se!lec14Qs6VdnSHfaMn!=2_k}8o(zwbMa+x>lh*Gj3}pxqnUyW|PrSH9=M<~}F1A4PWlpcc>=`0sX('
    'J#MM4Q16$Xd`HFt28;2=!mNJ3_r+STQpM52ow$Io6HAaS_Gh>KXX8+AS>BV}g?>USMK&rL<^<Jfky-UilqCUt63?<Ik7$L7a~>i(%1;yRQWkSLp?IV^um8H9ucX_LAX)bPk(^CHeEf*IEvJaBCpb<^'
    'Rp&_NAus1<R&tQd%NSKbofhR3Mc*@McLJ?vdZxFS9&|B4lWLu<oylu*t9GCxQ&Z&7gxHRKG7u|pGd5j#YBojU%8%X&ql6Z1Y>h&is*^VWLQ^ufMfRUWdm$H<c%PCZ)qI9%viH{?X8S>9rXWms7J}&o'
    'cG622_o@z^rva=%-3KQ6kFqm+G(Pna>lb_$+o(rSSfMGJ;o3yL2sAgaPCDX=Fb1XjgE}>x969KrhBrDiI+UbB3u>k&YPw94Hc3;wf<X;G=7z9B1^9jNTpU`14LU?ukm#7UAYa*-PIyVFXN#nDSy(|h'
    'TArTba)u)6>mAq9EoX<F?x%fjml$j{34jC$ro;p*8f;jU)#j(TefBb~T$G{CpH8A>3eqN}#kmE)dmuKXNyfP;_aY!kdiAcD(F7HEM9JLfXuI(=r%OUGY9xvjP4g+LvD6UJ4yZDxKB+XTg1nR3L%m!O'
    'uOe2a=EgiSmn-VBB;{H1=+;=J$2*MJ-l$M8OU)Pua`cYs;hp^IP@9j^GLvfz_uPZpWhPH3UcQ6Aa)c9ogxLs_O{FGBF7`w8kOZ>GNEMmQOr1m&3aic)j<0|#S{zm)ds~?O<BBX6=JU~%w^H1Qh0wUa'
    'H0&b=B{ChDDaE*jK8Q44DZiDw!i%Kv<1-q=+u9;k6t$1nn<fLb7eRCrBFM^V#|c#;jQ=WIl=~?TeGJ8kw884HlZp=I0wUQU<wH>IM+NxAP=6D7<Ac<AuXd0)QVI&~pbIF%`bG#+r-n_LuEx52!q()a'
    'ec@t*H0cOObzmiD_x0;^!c<mfT*TjMD0IlNmtwgF)f~Z~VU=!1_bIexc%yG)EdAEmqXaah#HA)K<H|0K<g3tF`L8qB<IXBhYQ%oWx<l1}xVtP>BNvlD`+kxJ{7wl?JBOCF>ku~g&a4bRPmB>nmh!hF'
    '{SPqq-!!Eu2#K*fD~+1e9u+b(jA36=G#@qB11uwNtsCg!FD(z7|I-xr%8A^Y&)I7f48h>TtqSbopXL+F*E}8)TpHN8;Pnm*Cr863=X<gsG<h}BInWwo^=^2Ok%Ei9y>1qU&P=b2y*3E15Xx?#s367-'
    'DeO2dNFg~oNsN!Tx#-@gkh<uh@huL#xEgHoHnc`Vd2fRl0$S^4!2z3?4^pk`#n4KG$H|E9j`VMaThMO#uEfndCciCXd_jbGzvP#uS;`EZ<oxlD0=_>bJRU#FyQVanP$QBXU!miy@i5lpw>?spZ?L+U'
    'eW@I-9${=-CkeEWI})&FxOan-j1;5@^j&BHV^M<)Hl_Dx4i^g|`eM~&lTQ1>B0@JDzfJwB1ji?cnbuPz?GCX{60pNSAgmS81zJrQ%ShA{8$Yh(D_lirLoPU;7sW{Udt)>nsaW8~6ev|mJ{1mqg#8D8'
    'rESd=Y1#8EB2)51ENvs~6P0yGI&n@z_VV^5duCB}B}7XJyEPjKGZCF3sFAZS0t~)h5mcA1bCqBV0xKh)+DLA*BEJHJJrxn33b2mqyB`IN6_fX&2|V&_HugEFK9IGFv4`XzNPwRRS$J!*4<H08d?$~B'
    'enNK%ci=g^1fG)y1S4TDZ_0*I=qE^YTmEuZNoOB1MQLcTAr)|k$(4+eXb+mT96eFM77QVnWrFU!{)|(ibmy?82K<sTrYKD0P^QBWfuu+E*AR2)=gCm$dJiR{Bfh!{h1l|d=G2MU%$C?sJRq=%n%2#Z'
    'E#N3)Z2Wve*d0iS3Cj*F>=RNoub!%qS0HXOP3>wx6e2cALH2{lY9a&%L43pzdOen!!5CY-WIN3upQ~?Zq=S~H(3nE`<7_y#w(5}WH*7EpSr{K|S{_;&u*EufJbW>C@v_9|b^|co0(-<ie!E1<_uJME'
    'BjhV0ai1O0j(6-gOXa5K$f9Og{f({XZNhjOa~hDT80QC!p|E)vXsO+9_2X}hZyYCf1FgJP$bZ@oD_&l83LLZ)B{0w|-4PPOehVa#^5O52f6R)n%=@#PRkMB~_;ttdjqbP$YIgWT1@US<+@2NJafub<'
    'vU;jXZ94=Z>Mb?%(}*5S|HE}pm$AaBgUhJaMN-;{&_`rtEpaHIR+{DvCZr!TubpHon9CdrbK0F<v`@A+&$O(t?r8xV`~)|_`bN4ODzc9Yw(pA^1*x<c^>z+VjaBgVy%-;KwpLG@x)13)`&)lR(DhN-'
    '&;lVb%(oaj+o{-GffAUk-y3Z&XnWZ?Z?0rsHpXFbO12`M+qAD)$=mdi^J^EnAeg>{4YaYERj4hc8zhsCBuDQtU60Hx31Cep$PBT~l<#;6)&s>ULf>X~VR}=p3aM@OLx2!j+>)+Z%s69c?n(lCQ$ak#'
    ';$}rnZc5WpDvV@6C+7K<Dtc>)s@*A!S()G=PPVDC6aSF}XzULg<z9;_*RVY^N6^|YJ8uTvj!RDy0b0f|n50P?HI;_jl9<6(oE}jj!{mMAqU<;l<3h%4L}K+IQ3J=Yu%2%`4NIUECTsN=b3^v-R5obH'
    'TClZhidRp<C*DcXJ)y~jy0$~uq5#$PfF?<BA#B023@drjv=p;C!-+=)9clmK3>-GagKX?cnqzyw>8JJB6j#${=>VD3^&BKUV&i68ZagpP%}UzN(beUug><GQA1IoU$<|B;ceXjgypsY*2%7@d{o^>E'
    ';tM?}T8v|Kk~d@67YcN9;nR?BYN5f0?A0~Eu<o+v>3r{q<U#1UVM@?=4pb;Q--ZOupw@IIav%*F(C3sNS0e|UE^r7=1xkmY#ueFvozZO)8Z0X7H{l&q>V+|`5w>d<f!-?FshQYp=PYuCI0Fd(p>xkp'
    'n6DouO3rY60rB2Vc;0It{9Vx#zV_=utjLOMA8OOemd)r-Ha?i>TJv0Gw>>8|Y_I03prsB=IT#_2C&f$i7rrsWpxD&tZ9$J2f#w?aQ2E|jXfIHN49x>_Q>UJ~1DMY$9g}afR-Mah9w1N{H}d`Is~*<('
    '8f|T*9K0v^@sl7HJVd@w=}|to=5IPgC&c>D3A;jy2nhh_a$6ap4Ubc8wBbJhv9X+NX^&FQ$9Xt}mXB-0g8&{^h5u2JD$v=L!D(lQ6IJ#IBS!KcSvRd@$YCkocWcO+1SrPyH3I=m_|U9`VmBOK%zlrt'
    'TQY(kGIDdCh3`I|uUNyx#%j#{jd@nKg2~ikMn2+HcPzn8qe0`UvF=|n_FhEHA1Eg-A~C4^nBqQis*Kr@F;)h3hnyiz0oTd9w`1oR648-c)Btqm)WykoGJgWBLjdp7L!X&H-uJ-%1Xh?8xo_5BOTj?$'
    ';ZM2w2R4Z`;SjnKGK*$mqvwL~qbgZ6hyqr~<*zJYK|60@tklBTxG*|BT!6OVZ%FDD$_@{FtJI6^EZ8~<Z;OZm5&i^PHcx{?MJ>ypqUpdOSTnHgZ!c{t=Kc^9qMqoPJ4nlV$THnq7{?d=ofGTEg51p#'
    'R!|?~1r~TYe%X98%)&o9F?2n?15px~berpGSV#28F;s9Tu9e2lJts-9fVT5w(YhX2OL9vVZY3%utPDN;O9T5F;=(E?i;bGNN3~Z|$ks}hBqs^`N2t}dYSmwMU64J<Ea~L)cP4M3cuOLMmu_uxWqc<k'
    'Zm)-Z%i&F_>=iMvZ`7~677)))wtWp0Z0^RL8g|3(faMTG@vg0`XIfE-P@$5{z(S|Qp>Ge8c9AGz(6yG*u_<G(6-HM5-_Xn&;!6wTi*JR0Ou8>K=Z{IJ4%1K6qa-X2zp)Jde&v(td?uZNY5E73b&|PE'
    'WPI4t9|5kjx0xWgT6nVj9Mx<z-bkP_?f6q2IN1t=Qu={w15h-K6gFYy8QClNhj)v+PjN*5QTtXw?lXFiE|vtHZkw_dG2!y;HgF4OT)rh=z#g{MQ;gF=L>y;bN*ehkiPTUGi(`zYZ-w-hu)@F%!psFj'
    '@|6kmpY~$u;@D16H8n&HBc2W`a=nK9szlBmdczi)V0G#>1KUfpPhS|5odir2OS}`9!p1KXRtTI6Rvge($=8z`a%Vm6bx~DsYk-gpu&ql7m!`|d3DV9Qn|{O|P$ym*#FkKR4A>3bov%><T?=h=4)d`g'
    'ZW?f}2AF-QDQ4Q8uieU2>?zSlBh&lkq}8beogO)EQ`<ruxQJB3(V}kkmCk-9ykjvPZDBna9;!WpKn;0*psb%DQp%I<+Xv|OVz|byd}eD4!xTcgRS_P7dKm~E9>zjO-0|YS+4rZK{4>|J$ffccUW~iH'
    'mZ0zRZCi7d|DP^>XzT13xua`Pm}OZfo&bW@Ee3tVN7C+u&g=NtyKww7(oC8L`Sd_##~74z%TY@ul0;L-5t9~c+J&)eVQ4iuuW{qwLZP}pf__X7a9)qjXDgi1IXG$gjMp^DMxs4~#J0gDZ8~LCz0`kQ'
    'F-^fBl4B`|$3jhujT~5-p@Os&E0Vn?8lsWW1KnGST;!(hNcKshi7c{FUoc>%qL(%WpOHbpH*Ru-gsa(#Y>}q!>AowcHiwLG1U$4fN8Q5aLto(}8h;_m_g~7>G*fIcPMA#TcA`66fsDcHbc>Pl3yOSn'
    'a1KToc1n<kc!-)SnS*^XlI01#q`QM(?*NOqX<!7?`=J2)k<y_9kzafi->$)|saxXqNl7Ge*cz&~5pBny?Sh{GrkJuOphEM_!iLsMBjCL<033>roIHVO3g5}ratv*U0usidMnk|0G|m9xfG->#w=8>T'
    'tMX%)mShC**4tjSrNHw;ka}|J;=NAx5%Pm!M%_K7Au33HWY{$1JuQ(+BzG)v&IQY=3UoUWlUx!V!>i6BGL4a7W^8sgljcW6rgm(0?sHj<PJmeX&Mi;8(dw)#=o0<?P%{riCR#XcILx*w?-_xo!cl2F'
    '>sLd_^8qkcr~lXn{bS0cbUxHOa*lz9<nQ2J^@?JK`aFt5B2C)lhg`!^eJ1)!{{fz2G$WeOhyuhIA>Sy}G%*M?^N833qvcRhbD5|bCCsXr)pB%twj}wO2@1)c6^ugjC3#~vP3lHi-a^lxvbfZq)8ot8'
    'Y-GUA7%0`Cm8a&!QvMR4zT@A-UDO@B0w!mL;}(RwRGM23O5juWOb;h_R$LGO7;JvQGIUEE_)IRckr~?!(Ru)W<x(S#;>&T<2B7X&VSAGW01e(FS&jame<SJM%XbF0GsD|xhL!XQk9V0ijj$Ows;gk`'
    'P(r~#!p;&U^~efQ+sJ0>VEBE5BFWUQR69?SSW~)~ysLVan$oufrfqUKPi{wwf25U!>eMOg0g@<*Ru}9S{%I?a`XeOmbrf^RPxesl>_pQ2z}V2)LY0FijINk-S?Q#6kBa7*L6ZvMw3@`Af7(OJ;+E6j'
    '-_4ya=$P||a>yVQrG=(ED0oo*L|fFjF*Vt;FFzthTYsxe!NJ`qly59%LlA7DaYMz(2s;w)!g!!=a}3N_p`cqR*hLq!#D^ja>yIDl5N{M?sU=U*jwy9lra+UX&XhjO#kb{e*_k`opV)oBzG;k)L^?LM'
    '&T3DJn@jmAEi|id4J@cdrc+C|qJp5T-M;=fef418&OpRMCT|u=cj0m4#n|05+moyW8b%9fokezUlsd&WtG37!M(CD#9%}kFr;_KfPCnh+=+CPFdZUTJgA)(W!l5!FyRzKz(IVBEgQOBJdX|$jdtR_`'
    'XFfF774BEj;6oQ;kjps<lQ7VCJg@Kmt}>E$NmBq6R~nJrk)9I^uuIj9tlev_p1U5u7PMh1(c)o`q@5O90uL{HLg-c_oM*+MSws?<VY%N@@WP-mL5tfDmh_z=y9gFm<xWnW$mQyMh~4Yp1-aY^urEpc'
    'Dli|2W&*71H(In`0q<XYP=r{9r=-ON@4=03PjZYhF2+btOBN(C84)<F#E~kpRgZ8$zEX$Lv?7$M)^JmuY>{{g#z1*w9LBB11`nv>*l@p&=Rq+4E<$hLMd+1%LyxM-RNNZ85?UlKNHrWN8dWYpKHwf*'
    'fr0d&qq%&#m%gv$`lH0XLr74LX~0v-Fy2ILU!;3`8C5hjq|CVkl#?0d(9@#@)V=3~nag)IF6h+%pRUd=Npc;Bp<D3=9AWCMxLcdWPf7$pR{wR(-0sS9+7=(c!AS5Ht}fpe=eSL@ynOG?H1@9$PRGpy'
    'taYKppt4bHV5RaAI7Rx;x_{<g-Tov<0jcZvT)cAq3mE8d4F94pKhKfT<~iA0OIfi)Ye8Y2RNwniGh~@a!)ZWU;DVw1mkMZOxSKmW)Y_ofhs;##*mdi|wby;$0j@0~z9q%;1hCjp^&?4_Ty9<9`(8Qk'
    '(2Ka3<qM*xTAHr#$>dC7tZrg2!KZm&5&lZ9;$o)+>{k`@z#MR(=jwD{4HhmSO!fPgzrS^lG#2Y=GgS}?M48cB7}PMM;O+cIj-<4$yAwJ%uml?2alSd9!m8fP=T7fO&T>!}f{GSyN+3nECxSqI0JNWo'
    'v%Q#!-}5qVX|K>*3!SHruGA3-OoF%FsU0uu%(@sUsi^mv;soiW-3Q~`%j26-k%%nIroH&%Je~-5+2@+?^UMDFUv-fS9duXQSwbCnu1~!;(oxe!MjH*NAn1CFeQv1pBM#N!?9iSX`=7$jNmw>|aL>Iu'
    'ivN{QlExmfmLy(|5L4e5)ZBFAu}@+?PlEWM0>e3TUS_|=on2Ayx5Q5N`FRN!Kzlgkfh4L$dM=zM2)QyNChrRsY+~R*GX~U@eXP)trYLP$^^|v<TyBZgbO-fPRp6xy>JS%R==odjCWX$q@h!nz&_Ru#'
    'QKm#HPs-IY2-MU$<c|d1`x3$&5Y(2)#WivbhcNsf?%w4eX2uAKP=gQpy{$J9>OtQO7#zTF(R>GN0W;We(6e^Vwj65JITNZhP8t&MhGGtweb_iTZqS=GoucDmg?leVvWC|XsJV5avWZVaf{zWRpH-9e'
    'b1nBf?4gPTDvWYLa-aFvB^{@&e{u<hB^;48_f}arKE0t=@_4mB;faKce)_MekrnB8D_o=}hS&~d@cp{JlzRB-05yryX|=zb0&P3SU+1u`lr$r{k3C7^6$UmQ*&jDHk=^<?6ETv>+Vgk9C+%`WTBE<n'
    'x6&gjWL^01=8x=n)NdhS?~UQKF%)a@a9;7A=IgFyCiYCK&G)a8dj4UIrmV6mg1(``003)49fa}s2Nh0_xzZOpwjB@{W<hF}v!&Ot9h4ZcZJKyi=NCi}j?EMbw=^80W7~2#4zc0y3i+Q3f+B6bMQFx|'
    'X>f9+;5*n!`_JBbhYiX!4bx<6gp7+NxC~r1@!Y3M85sk<q+t1JN4^6i9i;~Ve$a+Aq+Z}U_O<qBHX5QHtI6wX1k<jpQX2YAZn>Z30*%gOrQp`oHS~WX&!WV9tB~9uruyg!t*3)u!dZWN(gjCXf^qj*'
    'HAgcj0VYk~J)$)l`QG+KcE@~3e6i1oQxFlUuN7Y!k!lZiidAcf`y}^p(t!xrd3bL6O}C<;rvIg>tD0r;NQc3)xVYri4l&E_BH#8#4baIVy=TrK_?SiUJMnQlPCrLG7(*Rq=CULabyQT`*3Bq6!sjOQ'
    'N34p576}?@lu9<{hcjVH*gmPb=`_|C$o|+lj)ziyW<wu=Rk`zROFEt}j4?)^c8K6aq=}<`Q0Ov!lrs5;aj)}f8EmH28Tqgu?@>_b96r_2Z1mD@75nvs!kR2wUks`?-TimW*vm~-F1y7BgmMw9R2rN|'
    '{;rBIc9{q&CIP-XmQh9DQ@=*WUx|Er23w(QqaTR3xR=(KI{2$w`$4~r^)2#dKS_{Fe*QkqoLew<OAW-3)fh2vd138~m_+M|)Ne9X8QLCvb1U_Kg>tScY4!4a(5WCH9)GY<&I~HEh(obN`g$WCQN+b$'
    '!U~&Zz#zMXikqq=z3M`u!NR)A6);@~OV-a915u-=!MKm`fUw&SWH=RMZ^r1C6&i^lai4v}aiJgd>S#XU+(*vP%jMbk{2gC=T_i=VWy=22QPxsE6Q^;DMYkD${9P_=3KD$yY2{DQm3@KNL?iThBtoGd'
    'yy1mT)v`@D7sOFNuuJ0xpU3c`Y{kCV7s=>Uz1BnjHn8-$&sAl{=nT8bWX4*kQ9A=Httg2%_5}W_2Gh0ERoO%IK%%=WfL)s`SW5sEaJA2j7dLa@-=Y>rd4dKO&=z!-NXySZ+$ZHr2^CYxE5ji-JrS9C'
    '8B?j$BhD`k*glrW7K2*)$r@klgZ*3wUv2v*Y{c_o>1^~p3@v=54Vvn~DSYGCvWVYqN%H!Z<e2BQU<fCS1e0KWt_W6P3&ivn0|QuELMtAic|YS;w4Ij-@GZPr8B4%A(*k?RIn1gi)vpemw5qzXrdhv('
    'DzbqdkK~q;)`-JWJhlg?xcd?XoqsJK_dWg?A{xwCWDZJ$mDg7g+)eY8V-{^aEaXsi8Jh}5k^7yw(hH!|W73(h)?@uQwBQp$^V1N%WxPO-G_R4svlc@=)(6_WS;k=W1f=yz(vGL3|7n6L*JJflsSDEA'
    'Jt+73D7p?5aM7u;j}^VIdfBK`IUP-D!(@g*x^^|Hho*V}tiK{5ExxP%2Ki^N7amx${m%N`+&U(|xm9iEs{m*V@#jljDL$&^+ZB3NQT7pQmAG1Hn;UudjR}Do2n>WX4&0gz5A@;?9*x;f9t^<;W9hXp'
    'X<-zg7>c%@RP|bX<B1cmq{<;TOI2?jNh~RcaA`Z2<Td3_Ft$Y}+c^%HlIQULm`{l^8!ggS-0hdMslQ}7FC337RKbhGg+Vu;LS}nZ`h<N{PHNEkMIbjfX<6ZHqFoIhR*HUm*#Xy_qMpJP<|D2O9@Q|g'
    '6QZAA>!cLVgpK*43^&Ry(g!Z4xF@-xV?`y5NyG%WX0Yp>Vj{42+@W1Pn^GM)0SU$cFWyMX-uXum4tWo>2Y_XkKa&N?$*HloB<1cA7F-|BMYZ{PA;>2d6@KU`&HwTabxOCu6>UqqsG<2r&1M`<hZIb2'
    'nD$j=%YLc`JAJJqrUI$-UwEa&=u{d5#5ztgZ#&&9Aj~b94HpF?UXLhAum%Mb_IaboD{?DtU5sdh^=N(Ho|FN|ZTUwB!9Y&HONrvk6!n+e;4RnfCL+%oBCq<BB#4E6@S9tH<Hp-`zv6V1@%`O9R_y*i'
    '<0oGH`z>0n17(I5)=N?AfhV#`9Tz4u%RdrUn0y1xn1xYD%2=K^93j|7X?QPFt5_C=hd#y;u8yL7s%Z%R0vTvnynQr?gCX!?F@VgPMw#uD7QhwI@QR;?^(<QYtY|eFzun4n@}r8hb9}$J5f*24Ju`z^'
    'i;TsS_q&MT#)++DO5cM<VL~7Jn!r$K6B+&BFO!0N+Z}e%LdfU#uVPZWJSfsO&QQ_HmGE$Ny|gN0IA$VAiP@kPfKLh}-n9-*IG64w>L;}5TmERsHTdIS;knF$h#heZUy7Q+M4;eMVxl@=_>j}AJPoMS'
    'kzyMz3~`DxHw^{i1XKQR5`eeA3ElSnNuf;UPAYV&Qp5^ej3reJLkhC_C*h_=z}%P04F;OL82C-7JdCn_qqbrsvJJi0HSpK2cCh_Vw}7)pfy-Y^(j_)4A8#ris#8-b-uW}xM)7>pzCZQ&dRg{~o7mH&'
    'E%HA&f;Xio{xN}SXiaTp4SAi?z9*lW&0TFpLW9h(O#!`U=65?5nBTnzF=jq4?8mf}*aCZ)$E+|d1w|z0F-=h-TW}}jS~fm<J|H&He@r*b{6oLl+JltA=$szXGv=W2%2mo#o6w6Dm@r5xu&Fhe7_{z#'
    'TJ}Y-i7}*%Cxj7pLa&n}V&{WcRjUw2O%1QGG~C{+L3Gh#Vz$@_ls`QDNXzXpu0`b+`2nSpFFTlRU%B+cQpSM`lhxHo*rbU0uJYKUQzS{Y1L>klj$aCU!XD~7qyLO6A=iJ#Xm6+$ns{$Th9k!&>u+-W'
    '6fng~B$vOoBKJKIjw=Lb@p;J_@ya-DaZt`<rvR#dVe)tn2|eyuX>K~K4bGkJ1lFRAGN4G7;>Iz*^MFAtXb|fZRJln@=ENY+Sqkgi@jl0_aoI||<}07KikNF87?%1du6eMk^9tyW2VL~NLxnQ=%MEB6'
    'JVx;+06Axl^{qZsBnAU+cS3tnRi`FeR|ykGi%H;%xW@W7>khZt_pdvF-kc@L-+02K;Rcg5@l*X$B=2n0_1u@t7tO{dXD0ZaDTR$(91i}99-I*!rxoGn%u$zbrRt$dnSNV~kBeu2-!6Q08_%I}9X0WG'
    'g%3zDCpgsv!j1>hztTw+{K)7(_8ee2Z@wZ1ILI!pzxS>o7yyUN_FsGukkJVc!RQLKWG<=h^(+AhWspnkg~=|T8sfb}XKLe%rT@E6FWkLb)WlWB!X)Vxm=5|{Xik>bw*j?#1G!cr55A=_pbux--xC(U'
    'Hg5cu1Cs+00JQrS+}TR3s?$J@haR`ea(mA3wOJzAc?*6wW@oxo%1Y_tE%fa(GVzlB0+f*yBkeJVWj-n1h6Zj!?Nsqj%bv8&x1hrrn&YC1XFPuo<4}tCGGy{HxcLhzbEBG<aeh7i_z8@8W_$h23H#ai'
    'Ew-t}-K(7<EraTaFM#t;l!7UB(<Lu_cG<J?i&=8icG-|?%2J*2=3R+%v=bM)#t5p#Y^mfO?^U0T5EAI7^M0XV%%JZoA|VI!LJIN&8~iZF2c3<2PgI`3;H-E#E=MZUyHXI^*ZHKMzi@PXhnHD*o9O|V'
    'yq^byTc|u#JR;D1@fa}BRpp2o>F|XfL`SN9PzB6r_6-j*IUPlbBGG?*3caYLywP&lL(p5~1w0^;Z=Hp>S&Ad-szFkcwMj9QEf1aHcx*VV@JPhIal-<+nGn<&1hB$QH08VC13$SK#B}-hHIx&CQ0Hec'
    'U*e1mf~e{}@s<>S-crDsVCT{FV-9#ddHSa|#5J`sQCIM4xP|Hnm+Z5oMZx-@C&+PZH961~5n={mx&hHf@tkpdN3oPLz@=%%F@t~r#waRslxO#fgB_pF*v${B*^_6zAdKNPt@Ns%YMk~hq8hCz!Oq+p'
    'aMu2PZBF5}h%d<-lV|!#(xjjnUu2MffS2Od#?X~1Gm?8>$|^;MQAb!XaOzw>4<RH6#zy0j;xzeZt~}}zVr}ij4j5_94KY9qetIPCwm{k8HCzfjc$0C<=Ys81&i*ziC4oC;2$9*q;=8VLHGKMi3!Y0-'
    'sut#)g@A$<<oAJOi~ywCzgQ!a5C6WE&Sf}cz~2%3hdZW8_r(5}Y`%>w!23k`4UEIiQmn8RasAP>`(mQ~g0y=<M(lkeVYtO?8`*0wpq{~Tz?|ypaN0Tw^tNh9_q&vWJX1Hk01!)b7dYEFX<NDS*DKWT'
    'A?J+Hch~%jw)s+!u(^iw0ME++Cy*B6mwms~J51xWl*i`1$<F1NXDr!@1g9-zaWq0tStRNcBwRyDLA&SA(3^uxE#4G^>TLNr1dcO~$8YPiPY`|oz7|@;juK6|+|UyFaQRGJu6XEF_w7Tb#o}E2e1OKF'
    'P_zW+q3G*=-rD{Ey$aV&AkirtZd_x+?;;(7d|fqdf$qflqq)V(wH2KHZPtwsA2c1$EG?L0oL=$XkLL^6NdQ~*dJj0S>-6jzKJUN(%f5`TuZ7_pvc7R+^<$)HhryjV)0<%|X!3tI{QpK>XC+m?H8EDQ'
    '=X)}3YzBh5rX8_#11`9wkf@Q1I~iDLT$S_`wra^ZcK^+fS&Al>o}a3lM|UGg9e<eUr#1wZ2G|X}P=a(BCgBms<#Xn(C1DAIA@i6zMDzGJivGFsD6DwECIMPL!^!DApM;T8t8JS36r}QSb1hCJY8!VV'
    'NK4fzR8o>8Y^n7L{?!CL!&7#M@>>j1vr40dDFbTrs=p=ZZbL{(Y0rA1h>M2DBy}FamPk`fYJSCOq%LJ?fsb*sCC=Rp@hybbJy?7zQUg?T`qs?KLt0f2?^k%_GS|DZH5z%9Zb1b2#E}J}_a#w!OYl!I'
    'fV!E)3*=N=t*;>cJ@Z&g1ijcInlSs9LOs&aWNYIGMTfsg%9s2P`<a=FzS#Asd8!HoLISy>DdwN_K^aPib{YPPlyi?&%YQ%J=03;LO%@)(2Wvs0Pa!a$E>;WJuF&az>d7MXWevyF;l4sD-v7b!L1_9m'
    '0%3g#z>xr(UZs<Alzp$LH9i!D#j-I-(W-RQU2;03ONZ=It}P|vF~u>~@Md}AmR9gkI602geg{Ljir8{gx?g6(C)DoLZMLX*_^3ZoS8ZgRM*qPujzO~clK-t{d8wuA451+mfv{mf8tog0q!}~&0}P#d'
    'bP8n%&D%`AG;_q@eDFToRGM$vOPy<^c(Z|NuYk|MP%KW!u6?(RlXvhdFHK4t6zN^c!5Zn9fmiJ+L3)m1m@xw%;o;tJgALk7UDWBaGlsY0P<zQ00@-Rj@;x<LjI@*m5)DL;&2?6gork*R-=SaYu>w}x'
    'EG1KNXo&jL-^ZGV7yqMpYe5%?x_VQPd&S!0^p9oNkr;JGJOo&^Y!AXpOP%8HW0u3K_<bjps*)6Z%AYE2<r~Pb_bO>UZ01)eo~wL>=`1C-<_aNHnQ)rlcL3_rLh-VnbvMnn?qit!T|eP6JS?upG{wVF'
    'T*q4EHa|Yk+sW15X7VX3rY^D`nAm}qgQ)r8`;P93SEtr2^$Z+;v5h;h8*htAPQ`735xrfLcpdZXkqlE-TOr7tvEqk>r1;OQ)EfA0U(R(H=MMT=SL5Z3@H~2eUy-Ze-n56_0$b~R@DpmE)3YjVfzl`Y'
    '3hK;-#!>f`y|9aH@|gKxn>0C0o4@-=_jw=bVwt+oWz@qJmL<O4kGA)@i>+|lOai^pD>FhqQT3%>v#)(If+-5Qs*FLxB>I%+b=(=Am6}`#<ileu+EJi!Xox-PcWy)5rwA`LDcvn$cC+zF4<)#o4?oWj'
    'wtN467O8-q_*vLTHhq2PO|f^oZwd_r3fr+lAjUrb*|i4Sl85_~zHCP7)%gVF#-9E@`WO7O0rLP#-TwoAG<mo'
)   # 都道府県の形（国土数値情報 行政区域データを加工したもの。さわらない）
CITY_Z = (
    'c-nM*>3Y@1()A7bht!f<(tB;^2SW%LY=#U5f{B@jFd3V{Krj~rd)vN?uhv>stu2%9IXObR)as$S=Bkz#8#kBlKc1ZZ{r~D=SUb7<+w$S-qwS6VYpb=z-t*=975r$LwZ-e#i=C_dF|Hjwy>j%&E`FqL'
    'ZSnT);_CxG>DG>(TwCmaz>jWRJKlKa@3igO^4|I7_A`Iy=<w0Wlb8O^V&~tZtLymDr?tiA`Qsbw-of(j+aI4_o}B;sf4N>edi?j|@ukJbyL>pTEw^@;Uw7C?zqWX@Ve`O`+IrvF_h$8o8U6VDCx7&q'
    '>+*pn(XXBS`SIi;r`Ow)z3V5pwmH{iXt=%DyU!oZ+VYn>M>~)4Badr84%SaDZn6WL-j^%K`)7O{O?2^j`~RA}ws`dP<kmm<fhApdzxe!uy^U+OgyZ!$j>pAs8_QQQ@upfk*?+vaw&fif9+&q%#gD!F'
    'Q?teA^NwWvF!W!07|jm%{Yh%qPM+KjH1t@-;-5QwV&lBH<x6T>ZkZNqbN%u4x-SXM{`|OjM+7B9|F4&q+uX8t!1@-Ker4AKNyD4vwUbZZ78kDjB!IoWt)qiq_@n;ca{JZd)5hZ9+>e7-i$|{)8=uz-'
    'Xt8l~_S^P;_WS7eSM2L5==kmB#iu!Fu{rPM`0=;-^Q(U?E<K(PWHkP4Zw@-RVDt^p;^NnnN6!qjw%EP4eD)Q0%bTwZuY|pRbbRX-?oKW~J^uKHu!A?)AKY!+JbrS8caQ#D{QI7Fd(REF+<Sl@M<4c%'
    '-|zD7&)dh>G4k5+l@~VB(fU(@pZ&G?^#bn>uP*-hg$*u0!3r>sw>y4!{QeOTfp+h%IBfCoMciHAT)g4CM!iQb@A2JxpKS7cx_N&2itjGJ-1T)G-8<)ZAkS|%eG<!$Z)4$aHjIjmd)WH+mzdF6qjciq'
    '$G?|P&i>(85WTYL&i>Jr=MG+O-JD=2=kG7R{%-vo{qcDM8IK>mxwm}xczO4RNrS`1`X->fLBj%axnrOo2bYf?z5!_GvCVr1G6A%>_9&pA&)6m#^vA*ZlZS5rI^MW&a{iftjEe1M27+AVTN{v<Hrop?'
    'PVVdhWE^<>;WFO(^W%?$i~i#BpKW`97j2t9zMg?>Lf_9{UEKLPgBoobVfgDumktf_X#455gBFh;FLuA6A#d2~%**A&ztHN-<&%pyIKfXBPR`yl(D$=<zMtLse)b=}YsguDig$SfbS~c58ovU>8@3A2'
    '$(P@NS|Q4Ccf5-w8?D<yiIv-5guCzOuY5oE<@>q)8T4p-$Mz3{OrSq+tM?gnv9*1?an5(WKuwe`AHSc07H2+SKVPqNntRV}YTSdjCPL>R-VkIv{rVy{VE;1L8^2AFfKY$E0O-;4%^wG!0Od`*_-P+~'
    '@rFqKdfP~qcs>g)HUsfy1~Ps$onySB5kA}0(VfYrPn_)pdVI+m8imZDpjUDrXG7V63I6fcMxTL<;Ff#;&Opn1H=!s%SI<5#FCCETFF`@iK<}R%U;K9t+S*-go;6nUaZm0%J9@E=IX?Mxe179-{mu+}'
    '^z`}Br4PPy1*)6*>l-&ugE;41=S&+8FMj;Aytg$2nF7F0J^ng_nvgj8{AJ$ojR~6bbC78}O|5`*b9#i+Ad|C4H}0I?jUw(&J$Uus53tdz4;EK0F4zC$gL{i#?|~?$_58N6c=OwQiR%xSAK#yv{FO4('
    'S7oLqk7uA0(~r;2E?!+X!$X6-iq~KLw5z7*F5e4Qd2n<2<_@5|;bN$f0NTCgOaRqHVXK=N=;-jP({=$ZF5QJ~a*48g@#y*DJ|w!yCf}I?(hWhcZ%Wb}ZG1C~QRx4DckxLiyM1ym6hwjA%KihYo7o_+'
    '72b&X9{s!Aq8#82TU~nYl9f0A0fK$`@Wp)EhQTjXInv|Wli=_GfuVeMTiYiWH^^zYnS%~4oCd+(IJmIfeaAr$4i+~kS)To_{hdLNzP>glo`KAe!_C(3oDHo4VgLBc*BNN}>1k-)0{U_nB4`zKeCbjs'
    'rUH8WO;8HCGQyo-mam@7P+-O)SYuV3+isW$;(E8&kFG&oElj`ut$E!3dVJ<Amc^Sn2VMOO%4M~$<-5O+E`45p+L||fz3yaNK;O@u`F_^a)isX0cYFCBgDh`8hB>?nf-QAzOS`da4C~VI*LwuLf3n=$'
    'mkhNVf}Y;`@$bI?@rHwb+F0(dQwv}Ee(v)3b5sx-OWl1xyZ8O<J)4k*-Zx<+7GB<YHv_?t6Hyfq<igKTGg^+n&7~!#eRy*YDnw;3+8$yzE`K#+a0W8If;B81S)ewx;Ab=Gb`Q0=%V$!X1;m?~WLkXs'
    'v&dryE#KZNO29!z6({%3&s%N34C~;-zFDzo#hV%E<n}=bmCdt@D|fX!jvtxkXvG`0GB057K;&dMGmyy{8=at!U;}`j-9Fy<Fas_A-2orIy~Gi2eKQ%35k9<Iyp>sD-pc+x(XicU9#?;SxkZWc*i1+%'
    '-`gf19NoO1K_}4Bo!92KQo>wt#VuEzru4tJOyctH!V8lF^hdt@25$+L_~$>C>t|rMU)_<tf0j1Wt~&(oi;y|!5ZFK8&u)A_C(q^6es}_R-`ZqMdN_kfbF4zm1`ScS0zLlyr41(geWiy-Ti?&UHC%Ha'
    'AAc(kPIf<kKmWldb^3uRI~N&1R_XomH^a^1?G+N`=FREB%|~!bNfI|#hJAXnd;K)j=68JQs`+{BWMg`;y!&mrBO$T^wOw|~U4>#+`<H{&Hg1yOt{xwLUTp8qpyqD4ur8p*g;%FR%V+;Mb|w%!;+v;m'
    '1h&@CgiS%{_p_J3pZ(?gxpi{^)clG!x8+MC6c9wmnZNY9gHDXnwtk0rTZNiJfvHN+x=cphsJj3ewVeWi)LvbmfeiVsO$zAbudA+e3dn@l$@!1uraN~K0HMeI8df=d>Ziw-J}nRK%PBTX?u+}CzyoOe'
    '(}m@QOJoM~hvcgMI5=~%MS6$GFf#>`e^(Ctc43$eXCh;##i#r3S;Oi2__zDX&NPaUQR}@pazY8v@r^q+r5VTrYE+^xmirHY9Nx@9I}a8gDL#!)Ef^yz*FBly{I7Hqjl6Cc4>^^C5guZP#Ga;n$cVc)'
    'e|)*k-McoK+$US>@XsZ@pKdrkOi=g_yFWo~^6GRI3KeWd?w>cDR?36r?bkoPJS6nfUF|0<kGFEC0z?COch*WbGtlzg6}P0dHzd6?L1$lXFRoz=O(0t25J8&)QqU56zY0CR@_708&3VH||Cpejfo!q('
    '%~+x+%WTvaq$gq3yck74zB=I`&T?&w<oNVAC#%JyziiuV5<xEU(icO80x>sTFhe|=&#gcS0&MTDMyO@?BkwL<a_i}j_eWQ+$V$CbVi+a}7O%f?*LU8z*KGT{w{QK=poUxD-wCwy?lcHuU!-Lly14L>'
    'gB+A7$gQL6zmnf^GXufszi?jWJkhU!jiNIJqzSu-D^M8QvTaR)x#?h-kdMC#GQn^fbbS9l<@e=#W`+Yx>wE4g7LacE;@Nw?@()1o41~5a#*fw&2{J!@-yJ9zB-hs^!w?L<O(Il4oLhhXtI<98(<J!1'
    'hyR{>5b@}bj|h<B>8Cd?L}0c({Y_8JU3zXK9B<xYo3A@A%d7_wrsUf+*!Qz9V9}l>eWJm}&8bKC-R_=qO{Le|dfdHcMhk)&z?cQaw_i$U`oaqc5yNM%XCO$${ax3gQ>UN*K&=1H>(dVqCp&)?k@}zB'
    '_%lKrtIdsMzwVIzxgOsS-|joV$hw2OdAKnHfqgDrM?g$VvXBRH`gT9?Y{r?C$jOCZPuRzwe-WGg21EMoj?~0u^gyP(;dcn`*^IdvCI}t}%UU3n(cweWL7^5*z1{v=c>0Ei_bg0!_&Lm@fWp#MyavWj'
    'K*6<A^{Y^*0by*`cKfdR6{n%VqryrsQdXeUQ)2b)GcsmPkwnZWK)RWMjxX&*7%4#JiXn;|oZ(RL;ves6@s$x?zw&6<G=d5Fy$5a=nge^h&j6As<Uj8@k_yz`g?@82SD;4S3Zbq-O&(h?=`_>=yyjg*'
    'zqa`v7g>+VuRuW&vTjcvepRsd<m_d$f5_<!G%LjY7mPnsCMMlLAQF9KOEbQ%eLuVD`T@I%2KO#O7kC7HYuj|ga*Nb+bmzd*VPSl1zw{oZ8l9q6+LYKjgwgBQ6AWm*e`9(1mWyqH3`v%An1jrZ`Swtv'
    'cillo8dulJJbTZLjj-x#_b01HAfx@|y<gne76ufaat>XET3{Q2n7!+#n=h{Y;}e=e<DPqW=7R}ug%3^fnhImwIH0z*|IyYApyh)%bI`^=$5%{SKMYTK4}QAdHPL7jpFJ?C9CTVh=8?bifYnof-N?q('
    'S%4-MDxjrhhAh9w;MddDaVPx(3MF}HNp9_~LScoxyLuW5p<&s<Q&1R=*FOa{n*fpr{qV2Fnf239YkTzg)oJMB{_WGClh-dIj?Jtp-wkCrfv&EfZpG-!?hLeif8q3tX3Q^Tw5YLr6}KMGKu}j6O1-vW'
    'MxKHUr$Nid50E;ZwX(3C<u+#^<3EKpCXkW-ub1bocr)+*{XZd50|Xm?_fQ@RxYHvpa`*}evggt*64mZIcP${XU&uJv-a)JacZLf|3ZO@->gfG-Hy%$8H(}wub3f+F;)$%%gM*`w*ZdAnjajnp(Y&~I'
    'd_8h)O2xCsm-o!O(|B8MpjdF<yrts&o9J@$VviXlb145YJHt(j#fK|0PF^qXD!=&pQdp=yg{Ll+PR>0%x^|8uyt)DHg*JDY+GTcgZ~5m(4P-{l?eAy5A@FeaSMyvs!u{>YM_L}>o-FJ88!j_X)(?vn'
    '<a0&`aC(37d@XFftLv_Zg#m1usuD!!1qvR0ck?IcPOz$$;&#USkMd98V7iGa4_8a_=)4^00y2ZkrCtGHyFJIoeRk_=^Slcz3xgY<%ep$*{(A;mJUAbQT@V_K$9sy!A<^~KcL8CtOV8zOpaz2k^!2*C'
    '#I~dElo(AeF04E5T$Mq?yXS38V)&M?V&cPMBfiC^*Ce8~8Gm9kw1awhbUu26p3taTxs1_C3m;$Jm&1E>=dxq8fGkhwnYRLhFSj>;Q8(eGp8x6%A6g7*=QPx&;yv2*m3Pq13}kF%NcDh}76hnPb_xVy'
    'cawH~bNT#=v!OHX^1iKT$F=q1%7bw53dbrh#+NJ>^*3$#B{M(VMvG|qR#2*m_12*ah<9V2=N4)XCxI0<ps^=+WN*%(=EH<weDs$gLOTJBP+vI+eE0sWMDZ=l#7WgN3%NUk!ah+}xqx)T5w0Jau#(#P'
    '@yQ}}_h(R*;kc7ppo^C;muD5#3()cAdT8SEt|9mB+gU3J7v6go$2JeMS--gWUEWTBfYy8OW}p?79U$WM9}1{%%JE+JFb$0*QNRr?87v`HJArOp4evET!QQ)bsL7xG`MbISh)nehW%1!u)N%^y1vICj'
    '62?D2U>VB4|M6g|%{lb|^7ucXro1eN`5z;1{?~ktKHm7RwiX$A`h^8IX6k<+5t~X5wPHJU?V*c*=Mc|7gF`I(=^mab+Vk|g%+ZHbauZn|p2t_*ue<da$(Zx<%CEc%ad-IDS@h)Hm&M12UiIShpyN!-'
    '+(;4GQwrCZ<?)~FjA1Foel9$AO=~WiiEqNb-E;{Iq)FP+34JOF@xhrL>exI4FO=DS8PWZ(uR{PleBs4Kh(es#41RwdLz|NI80Mz~SMuin!hn$TqD+*cR_i|I_p|T6pS@*tUg~<jhL|w};={ffEVN-S'
    'Th#)Yi|docW^#81vMjQtAHyULD62;ljC%9OkAInd`*I^(umCMg7rHxIK&FsRx3Wpg2%kXL*ImOF(8>Pu(|vtE`^;Q3rZ}!Cb^}UM$laWr8R+P*Un996AQM+dXa1gnV4i;ZcDf;~Xx>wvT)1umV-{SR'
    'Kvvl3S|dP|#T)KUcs|%lxZYlHr%5G~Omn_=TLF7?<Ic&$Lk=B*`8o9P$G_Lq1BxtXyk0;S#sFa%c2}V=S!_#Z4X-@*c<a<k%su^v6-1$Na``Xh%V;A;Z5hJ%t|Kiv=6t#R%#w_7&d9Nck<MbAm@iqm'
    'kjG0c+T&R)%XOa#I}e_i7wLh9zx{?XDmOZIWGG*`8y5FL>FoVkpFuIeG{%j^s~0}=lXuU2<|kJ-jFmz<UBBb=HMWeITmP?RO5M40eE+7^*K+a?wixt$;se<edH1_+92?6;km=2a?YsN_%S+$F$ltho'
    'bVJbutL{{^85;1_lL$P}jt+zE!ydvR(a-MkCW<^P{Pq3J1r)`S6dY=9J+%+Jb*fbSw}8wpFdt<Gg0}tqOT-6XJy8JPa*TFei6!#E@#VWA5CUW@2j~SUKI5!Eb`;z<x}JfK?mh_<EI_&eb4{&GV##b='
    'ZMEF_<unNP3YqKU$zK=Tg15zOZO@^H_dTL+n`wK1cds18yP?LJHJIvIt^9LCg#)iudb)Md>e<K^*LJ<AbzwEgdeJ<}fc<{fna+Z!h-+_r4x5_;Y#~c&6vr{H_#Mh$l-)3v|8ejHcc^qRA-_T9Ct&k8'
    '?-}__<2a1*@g1T`8%(0Z6U7|`Ma;?=&t<@c7nW^s9zfHm41HozzLHm4x1bxz($dlo=t^23-)&QvRZ=_0{}^eWS8VHZ=qfn(H-hY0Z4?^H**3zZ;-{}xdAxY@*?+hfZDBcA+(%dLcoY|iW%59F^aT^{'
    '4mRy-^-Yn1;X+nMu&~^X=kB0}(|q{VBXQr)o`d!{7mf^LuBcM?A9@?Kc;oM*=jS}iQ=qo0?`K~xE`I*$fmMNekZT2sq$BTL6@<n!>Qej%7P^TX{eUC&TA__YB#9hs8~EeklGhB#1R&TPWGe>Nph`C*'
    'i}v9i#6O52K&9}0293(<_>H|@{T-Fq<@vX}7V5BsWe{=c{^1)C*DA>90Vdrlh<r8g5hQy5ub*0-8W)OSHk@?S^!v=q(=#$rIRC9w;55CGX`Db-K>O;38?bWh{ALFFbTIo3oSFVv1;O2X_jvx62yzB8'
    'lio@`W-lVwwIlg)uzYr3ip^KM3YuiqDs)1dhpD~z!w@Wm=Ni_$(8zM^UYh~}Rwg|~r%uk?ba8=Lp0wT3(<ja`D06lbxNxUC#G#8nTG<z}sgxp5BV4r!Bh-YsO6L!qoizl5aqF&LVA+0VvGbeXrm{&7'
    '^r_NYzb)GCibg#vGXXbM%5fEn6x`2HGf~`=o3(u#l^UzildUVXStcm#>7&<gJ!mt7Ztt+nWDaH0u;g>?T*@DNUhL||aRD7%h&VP+$*i2Oh~II(B7U!^u+qfj=;r(_%hLtvmyS<03Bj=P`}jAWuYlr}'
    'LxD}Zdp~S4506-_|Lql}04vfhtjqUc_NjPDxh~S&lPf2;-L<>niPEEsR3k_G2Pd!oid4&!+wSY2I%R*|T{(9%5tg%Xkn1t??p0A@uX|Vw*}U@O*vj^G7y_2HE$b>QisQ3eM{n=BNH5UEzmFGRpLp`4'
    'Ky87MS+hW6Ks5_5fAIj{#m{!YU@BtLB!UVa1Qi#kNe#D5tSI1+F$LauO2@2i(%=Ipi~>5^+kr+<v{L7&B5t);P~m3n?niez<+gdHS-8>nK3ixcM8nPl2V++Eq^@^=u?V=({|Y)xRezUu%qa1C<pR}y'
    'M!8o&q3z##(esr8HUDz4^~-7Kloxe%!g0^L2aobvW!aAZ{U=VRT(hGldqHuMfygxfcBKTVzgTcHd}HCsA`U3~m6Kw2H8`Sx-A|P)P*T^o>eKxh2w~u}OxtNdfWF;yl9)iR?;`VOF$7g`A{wvw@WCq#'
    'c$-15ll^^_)E+&57Yze6wbHpb?&Y6PLf{)x-fu_Af{W`bcY`9{Y`J9xBj{WNdBI0serO3bH{-6adwIp~0kp`Q&nnfqtQf*n`w8df?tMiN)seRGlT7th(7FZwBeK37t}&1GKxdu;u>=lPaMQbtG{0i`'
    '`eTduD1NzTR_YW{(X^G!{fZMS?p-|yb%mo8c)IgCg14JDzn^>X{rrpX=k4ZG1Z?hZ%f{VXZpmzZdB;+7E_f8}^afs2=F-<~NHf^JJXC<26{qV{c6IUbSy+<Kr}BvcJ^uW{i_%x2Q@z~`sx_~iD~PTc'
    '1`V-8OfU!jJ19@$tUzJ^-amJ`?c&>J#FAH`Z{LEMKW&|UaI*i-YXN4>IX|$-wTDsOy|MCm_uBEb3m(`mP$L}(Aq9m!wCtgTZMPRLhmP61?+S*;zZ710aqaloKc1~OdUmcjesK_4_HzsjoIHgk?ZqGN'
    'g+-F&vv(N+!cLI+)B8M1AU)#=Hyppavls5lVMO(pcP_?DmKJAgKNIl2<k<_9Mahw5FVGT_KMggjZ~NI#4>tZk4|L<M45};RftB;2AXJ)Y^?|Ko3UIGJFy=pc%8)q}#5ST@a2I{d0x~N>)Thl*(n0q#'
    'Xo-T(p>k-z?c6QQ^l&%o2Unm+um3dBe;SH?D+dV+6li1f(_O1j{WO$D<*t`R7AW*hFxv!$@baR%Rj8GeZ{GY5=<@dG)BT!&H9G!jG&3rt{8yn+kPq(u)WgF)--Q|U(Q`{W|J3jPt{s&AsqNOw|LDO&'
    '5kC%Y{oL<UBpq1{WYIoll`hkg{yc%88F)W~B4PJ<Yxb@MCs2{Q3WB7*e`5w(>C57>uWm@v!D%`;j3T6f!jD3hdJa`h*=eY(jGuadFL={sle6<o?X5yd7N^@HZujKnX(&XIwt8W8non69VM1yrh}($C'
    'OMuOOwmS2zucseO88f&PrTN>p-)Y%Kjx-*?Q#0ep3W`s?0r74k`v673PX4g%l+*oofB7vA<Q1r5_@~=K^nNH7T|lG8h==mSRs8#5*rijTX77s|q+ZsovjI^yV5Y)1MVoF|BJ-cH=R5^+_Pq;pZ#Q`v'
    'NO~(+ech@HZ^y}rYj1G0T{eNqD(~1tqXhn)lV{H&<)qY6v13`VapRnOw{A^qDlDzO?#y057MXE|IC*qgr=fHsOl=<BdxsbQKIcAZ0T~`p6z<tni$SCOl8IbT2n5K4nI&W60AN6MLpHJMkge<33*Ll>'
    '8BiIB^M-}Ig#l?5v%I_p*RU&kJ$ih14tj&Lh;xvo0aYwnK(O6k-<-Fysop+}q;No0yEFrpiYC?lU>`lc`~G>!vRp0i(stlCAmG2=cu(gwexE%3Mzehdq%&3Ydf#u$t%z_~{0?_JeutMFzr%|zzc=Q;'
    'nMXO*1a+v)u9ycHH1#X0Q{2UlT5{QWrBKkzZ>Z*WR~q2;hmlh``X#ztUcEC_AfTWRZyesYvMo!WE30wE&3=~C$&Rv&lUrV&wmi9ELm$8W)nA9pAQSrd+T}=kvH{|wcfP7D=_yFmBTV~e%3i7=)qa8Q'
    'MVVd!v7qqhhK4&oG7%tF6GlTQZaNzF=?CXZ>^M)@O=sr{2>Aui+XqP1GvtFOcRUn8$6^jLGPAmpZ6+KSH=dbdpT07{qXduaSQ9DZyp>=x*0%zUtiftS(Z?#tscaPl33>O%e?Wg4fnLCAs0+N)&|lxi'
    '2QyA}>N$kfew87aFY%|DTTvOKXs5>c_|weo{=aZxyrBafIBKdaBX~8+=gv4gpkCY)<(uIbs5Zb!8rc+2creb+mmWODjCCX<vj1<3TVWz}CvpQ(FYw!*+_|-*%P&KH*=dR|H{wGc-rvfnKlVIkfq=$N'
    'NrZ^Gp$_G^;;RUc{_?vhDYQZVeeW4iImdqdB!akxlUr9K%W`JVi;W}x`pX^XSR6}M83kx-1-)yCZN1ru!lQGSzMs8WvLlC4E^qa5Dm~CAbo{iLTv_;yfoDIS9f6%s9=)<PUVAtLE!RJoU8hsHAN5%d'
    '*4BQRfsS`Rd7)+jnR1SV3GpRc8WVi;hw4!sN)$htfgl8UKZ8zTi0NHRB&o*y<o>3gX22=*u=tLjy;5P1ZcamanBbS6+S*o`n1FrhN#;9uP^hOUlgG{F;NpuzEF!t#vGbEl@BFk00R90QJEHq>Pr=YL'
    '5!l&(48ub;H!ilBO18SEPf@j^lo;fsVnrIJSk{X@39{cU?0MD`!@uA6=!<<a2}`*)xnT~PVsr(h0wAwUvy)cJJKN0+G}TqDv@&`Tu0KDqN^37mmTg=>x|xH_X@7TS4x;KX)JBQr`p)7xkEFjl<Iz0&'
    '*A9g`^Z?Z6yzT3|Q4{XFX8~aa4WKy0m&f03KmzEnp^A&5wS=IKiAB}yAA7z7Fu@hBG#%>#1lF;ew-#Mi$2tWQYV@}~h1Qf`B`XF9-|5h~vWa0$7HldmdHJQE1F=)u;^6|qoYvpWKsxxQgJJwIR?$!8'
    'H#}x##-}D9pPU9U8#4z16VeSUt*-pk*XDe<#kKvP`u_KtCp)KBCWW5fn1Ns(=tX3ijoUr0bLnp!DN-^jV%@JVnl$o*s=kTfGcTjE3SXTIT3o*&Cia|&=Z_~EFaYxXhoAk2i9kE>6!D;gPf;sVd>#8t'
    'kbN7%+2C!Q3N;C5l>;owxB#O|BKF9py|t|)SaBdVKw5#6fmgA6J?G1NcA91eVy)z<R(prX*WS!qZQ_eGwst1BFMX20*P8t7>yLx0$1m@yxXhDb6G%5+>#y&sG2a?R4gvC$Ijf-Mt4BB)yb217s5EhF'
    'Bz}WcUp+hpdX54JD><0G`2L@hGdrjIUVc0iCQoT-a{a%dm#)tjU`(iDj;WQB*V9yh#rc8|DLS)x`b9hMi^9HBBmM^zb3QeX|CsGm6|g!2ih1A8QGgF8otjFRrRBw`=8S0}T+5HJL-`|?${(?DddCe$'
    '{n%Lffn1EI)b|di4;?TPrD7C%sba!UVewf~u!v|FOi#(fR$T7+ZwO*lpf3N8LtA!8AoAG8wzBiAqp7l<-<#R>I_|}ryD**HlvMTmYIHhc3^omS&wktRT%|=GPwqa5WT|HkEVOrLKT7zw&Y(^o4Q`y9'
    'R^i8z&1-`#tBM)b#Dt|_{kz?1M#Y1>M>>u1<MX2_oNY~~@>sm57p5$wnN{*(48_Oi-DEk|_rxZUv8$9RYbmI%zuof+bWH=o<JZga-IW5e4blgB3MecMix0*j0xO~Sy029zZlYFerL6_rZ$7s#blGB}'
    'f`%RdVgzSzQOpPE^lyF1aRy>l+3p-<2Lm2Ho4@$?IS&v_AW?1ky;7DDpdk6DFXG#RyZ=VA{MOajUTY*@#*6{aao`()veQkVy0$QR>=jb5wOt`u4fC}};oZM~<e@Aiv46QJx(^OO4o%b!%DQ*X>$2le'
    '4-aU?CkCCpEcoJ%zXbi8dqGBzE_>~^XKOr>rmW)GTV68l$BUL9@5l0AZz5T(zMV~2LjDLb1E0|0XC3>4$s1o#v$DlEQNQ@c14FiOG<>$_C&CM8`P(boKB_R5K$bk*3<PZ>9Xo++-~59>*S4(OX-1gB'
    'u9x<nzwbv0j{bP26pP&`{&!Wu2P?4jc@+=}Dh}cs4El`dR75j<$ijb@!>G_+*BNzLKK~XT-u>-}*jPoxgA&qNSIXP;kPf8VEKr^alCYC*{t*K^T6Fu2M?r;c1e8C1(diGo>Zkt>A1R*Vpec=6K+CNg'
    'R-iot!F#^<-ak9&N21E<-vUyl+YBU=CE_WZB)?en)xM<2s9%7v(7Q|_s4B#R;u1UsWDEui`N?e$!3zQYalZAZQ*E`6P6OdI6o(XVzdsFyD7vl+di#<9!;ZR{gG>{AJTn6!h^(530>XzHmHb$F@p%L~'
    'ODp>j&9@h)q2+UbGpIiJQcl$r=;i-_u4Enq#N#*Xk^GJC+j`*Jl?Tc_B&hK9FDF~GPVZj!K!n@9ETUDI=G_^vxYzSo9OL5Ws1(~=m#f9X`uJXjzGBIWjYm8ZIDdc=<<Czd;1E!Jn#)7l+flw?r8e&`'
    '%s}|MRUCMaR$7Ha;~QU7gkbvY*YvHi(&~@5?m88am1Mi#Dxf%p^yxpkn?4CJd7gG8xO`fvK=mQRC|6r~z?$(t{eTnHU_7w=h=nCpFMs+OM4Jw}&Y-4F>@3T4sJ=WX)Uyixaj@qct4|+?uj)qyELwG4'
    'RrC+e!%)}edtD80bZX+o$vrRZFv&IpA*y=s)eNK?pWlyv-}sT^?YlD&cK*S$*ua1uU4J*BLLj6#6t-a)`Hl9)=IvjtEl@dTvxZY$MgiIN_{^`d&0?vWk5}j+KtZYnWS016pY35(Kx6u1FBOx~4!AsN'
    'iYa6n%GN5s-GH>_ZtHzH>ya?4MrJ?yHo_aTKs;maadJDb#wa#qif?OxRzBhpAiIed?SmyB_PsL7l$VxPpg7l~Si;F)_mC6BVeF6oJ;nku6e5SI<b8oMI`@LoK0vyGJn=*Pd#)?Pk%-^njKuHoM@oD5'
    'Le8xFIc7}X50YJ7k5g1H??ut0sa&_-KVCa}bQsRYgR?H|;%m|8ZhJwMN2gVA2n*uj^*EHP&nz2Oe|+86R$p)r1wvN=G2RdxW{&^!j~5Mj2|3$SH*CZS4i@z4;{cZQp?2j+eysg7bF%h*PqnhILzM5E'
    '-gVh%wPKH6&p~!p?C`lh4EokTUu2@k%(ye_eu&x_UJ(j#z85_N6z<$_dy&i2VO|pn=Wfefj_(dK<Q3Z$zhk@NcWhVu4)eM^e+}pDbSsB$`~*F|d@uu{%;jGN6K=?Fd-2Kl8|I4pcNTutSs)mYZlRTf'
    '5|BeLWtrQV#o`g7Blq3Pm$VmOzD;3Z&1SLz8UEglmU;-yRlaN(AXXFY&OizQ&p`1FA!fa0qhawpw>*Ck-}-jvuYA(S3}k4ZD6HAC&lpnd;>K-g2@}6Dt#-AX*H&hqN7|pc-5JM0^?ierTT#Y`8Uj^y'
    '!bngS(N9^z+ul;-dS~CQUnr2r>ix#EaE0wdITobzFHRJbTF&l`XBexT!#KLSrH=xD)pV2`pULN^borgN2Qv`6i=vDI<%cqM{5z657Nr}amLK$2kp7*|-%D2=%t9frxrE5^s$A<qjuiy&lc<zmJpMYJ'
    'fD^;IJ}V&X)0MlPg!IpiT1dkz0ea9f_BQoB&?92f+d9a+A+N$e_t4MT^JbQhfdR00eGW2nNzuRp!p&{3+4&ac<)P(lXCM%r%d`L;-`wN}?`AK?0nGxU>H5umEFFudxp*baMdC{~ZOL-Eli*ZlUqnNA'
    'SGBKhlv*jWeNoZlEyqvx@l|I1ppo^`zYD}pujm-6?+zSuuQz<lFR4NLhG=#WZ(_Y5x!tf|p2fjDRZ82ZTAfHg9GVfX&@PfC{zcJ%+D%lYec6MD{P~Fto%r<m3RE}V!|DS|`h7q5yQx(BdPjVh-#_{A'
    '<#LILUqn9Hg%Ts(o&bSzvCpP@HUtN%;)@fW-#`@O^Cb^d8C%b)W&H^Pst3=#AXx^+s>reL4ZpT}Xek<erGFAJ?0oiT1q$fs-s32o<@cIYsU0poA}<%^Y$I^(g)S)9aww8=E=yOSColh<a!6BKJH@dX'
    '<OQome_tZ9(-OG~l!Rd0-hpQFT2-${e*F#Sbjwq(OcCa6+4%aaA0G9D5d#e~J;Cp^UYTnEJO8z5Uw3^zR~3Kk{-i2iub);ZSi1X|0WxN@kj@NbSAD+BGa~-&Ul%0-!l%WQV%74*B>rix3H0b`@oEpn'
    '4oqjhj&Dckgn@nij*;&0`#AzgtMoWQzg|Dx5J}3N$1~9KpVv-P6NoNa1RDf;7q)u=mA%oYqwhPVvEF<Jk|DvB1qcxU<z-N6YmO}o%AqQ*9rz*80`-rTor0n=?9Usgp{QaxvmSQO&kr_#ejuK9tLvu+'
    'Zf@z%%}nN5`Mucu3-V+Yv=S4YTHT!eKHV##RHvFC+`ArG9@9K=YJBw&sENz?u8_Gi3VF(>cZ(rn54M!Y`~F3v$jFi0;_F1JHGwFX4Ugh*Kfq=-g%^Rmx?!Jtjo?4aAXW}tM4avB;`}xLK+NLxZX8s&'
    '_9#xKJh|qs8a|nXFB*7|^tEj>?{2MIeX9pkz4C*4>=&=muv1cDMZ~vj1m3aeu@puGAp?ZJ#&YlG41~WAb76A^GI?axl{1iHIWrJ)lAe$(-S7QrH~uxw_@d8~(;!GReOkAGu+x7(oPl&h(BGT>0bcWP'
    'UVNH?bVK&JwXO)Qoo6T!9^lREdHpZW1PJ82?={}*UPX()igd<5BL$uO^<A*>GY>%+@yudK<)ed$G?uTP`2i-Zad!r?9Xk!0zSBB^@U_q{GmtrtiqA$zMm)DaPw9C^PcFn~e*+ZMqCX<=X5CZ!=79O1'
    'QV0<AtN-1I0O`i#+;P6>kLwX#*njL_^fI3JqY%thT=cIMz!1LkOMG(7jRuoE&Kxg`du{gS&cD-L38vcd4F3QD0?&^wFLoH2*!f)Qj3y`zh27K8Sp8=CX6K<y<fE&<_%RHsEQcxzsJ8FjU*K_&8Hfqf'
    'n=_EUAk6Npz*65reDse;1@$+$;>^ea@(NzO83i3LUcjr5+~EyBxEtS@<Ls1xJaj)`@$jveH{+wNelXt_qS7)8@5HBOH*c;CV{-QEzc%OiJ4f-==>lEeJ{KRbH`XZ7xIg^>8v5a1KQ-Tf0CMrKL!yM<'
    'u}iJ<$QgR|fi<^NcjYWuY{u3u%S-+UBba}^Y_3uQ6pAQ*hf0axp-;+h*NHr(B{Y8aI3+%{;F;jvclL!%4+X_pW^*l7k7YHlmWK|jc)NUb_R({ES;)cu-9I}Sdh4QRa^mUrOOU!=ackd7Qx0PKZZU_9'
    'k5s*#fe>?azcfH7MS8b4Z-v;A&L4BC@rAs{Gmzc5gQi(}wMY3b>jeE7bo9r=IHeV!=_pJAVJ~Fxtd5|2KT1&6kB=T)`V@cgt3Yq9ul!}Of-Bzq1pQ;rEx%b0_;l`97vMUWX9r;;?0(~k^4ZW+e&#zs'
    'kadqQMPT6ic}pu|l^aiHzfmc*{^oQm(2r6p1!NgqG+YHCeWznLQ+I~cw>$F}c{2mCP}988tM<h>|Eo62q#R%QJ)9H%jXzbnJ}&W<S5Xy?vc35F4&q**>WkoF4}_Xf_jo2%Zd75I&9oAyGO_R`=-qu8'
    'wVBSJ;-lF5WQb9aCw=h`e_*{&UwCP!mE+(@xB}+-!Uh90_muI$-)&q4=_Wou?q4pjItAA-Up{!)R^j&uy!co75aGWejO@92$N0xr8Ce!7*pHmFW&U0qC_V-s|J?mJCmztr6-CWnK;h&`%dSH4-2;6n'
    '$`TZwv)a5e1HsaIvoQl9;`(;qiDzoK9UsChAQ%%~GEqjb&m|u2#XK&C3fMX`C3y-I$0YCn<w>3bT|T;M-wZenoe~1TMd{aYVfF6i!zoiIRw-;}0lvOH{lHkjRK0(=tNiuJFdS3`vHbhb*kD!t`bWDj'
    'es<@0xp5Jn>+yiXrz^+z6=_u22Ebd-Q31<u#|HW9TWpqLUT)C<IoW>dBh%Y79@}Jo>)CXYlRWpx&2NhE^Df92kADe2d~@=gXcLJq7EeET#=k7Ge2SRVzXFAq@81XJyvguBGB=kC_p_Fs1Y!63dr<NB'
    'fw-~~z$N0(SryaYehA|riara}M4MM$7Z6y-c=@jjGpOCz-@-W+FMWk$4*nh05*#&Z{152cE3g^MH<*jHHGOc|K~~N9XnO`KIhEPFcF-}-SeJM0Yfyh~%t43yAi|%<eI9%iAZ**0+w)ea=ej%tA<A=o'
    'bN-@LJHFV8@aYpT!r4YX{nKH58dwM6@WlrI%M=!Tef7~jx~1Zg`n#(xP$7tSu7<0K0O#S#A5(GT8ef&W>T=dIrMw~b3J9N*++N(+pF!gTqwyPm3Fu%q{=7hGg+Cu4N2q|#K0kW5IUj+mwIuQkicdIr'
    'M7#`QA-A`F*7ubsfd6?_PQp6K)Ia>YcboCO3_&+;`gdMeL9h)~rdpu?0g_4Le^gU{BhGdWM+r|sVW`-b15QEleUV#87;=53tv++(cnv7hWOu&KKzQA($*t}A>*TW7h63IAFDMGz?UM}tCzDp7%Uf?4'
    '@?V82Ddz-V`n3$YDbq7ALwT}pN_GtXa*)0`Wli))2avuBg)~7OXS53cH{`lr8**ywVt>ZiE|p!Xyf$=WkDnPo2Q=vbvnEZ4cJ`;AhrVmqhBo7AmF($Ymp<3=hW#b$VW_N0KUm`~4Qpf7<K2vRs}7yw'
    '4a~rP+r|DSwcVkE4wsB+;L_Ka9|rF$d(hiowYH}i97A@!jn?96H=<MfquE1~amRM8-KDX{#ky+j?<Nn8{i*4pu|GaNw3v8{X|!n9VY*F^3)a>Q7z0DL_6MIeT8q&-`vc2E*WnI`=&<Mxc<DM!2;+7g'
    'X5XXTP&qm~%s_Z<a7SFBT}Jo083N<A^^!4K9=q5IOhdZ`lw|v(;f5DnT41QNc6|e6cNKPlTfwLNi6%Xo3=Qt8cz_P_2<#43OrzqyVJi~uFv$Tk7=g7BJ2PN^`<{2Um;tyNu+$MhM=XCd?2c83JqP8C'
    'gUw*HzvFE`YtTVsmj-tYnpBt-wybZlzXL8^?_=~W*OoCFh9td^RDduW4wD>x@SYTrupc0r4vo8(Ke0X7+72l0NaGE*7AR@aUu%Cx+qQdfqSkH!ry0BIOwzAXd)J^-k`L&wB}D+w9o9>VAmii~cO&T;'
    'U4hKBmkl=*XdlTlIj9(%(t{iOCi#BUc(=x;)IdaSe+fNcHnkd*n9x<7@e}K<2M|BdRAcaDe|&wYK`MF!-Pd53n%yU~!zS0Dp?bs}cD2T=YTz{0>;ON()3yDvb7QL!<0faY1mdcCGy#e$OsK+!R-o8w'
    '7}xsICe)8M7u)D;7sF&fupJ&4w%2;Q+MSU_KVZ5QhOBIow!L;4Z9>+|2v}`*M!@}8<IW~&ucBvr+V>;wT6Eu|E4Is+!NC47Bqm;A2P^Qjri(Ygmv*tyuqk%2cQdAzu>|m7-}iW6z4VYdJ;=h|z*EC+'
    '-vicncrf4&OU=d=Jp_O^#+*SQcGsd8d)f_v87cSOh$cNpt9-~j^xj{_(;n^Ev)`ee;kgI97@DvmAYuR|Rz}5KxgiG+S|G<5!mvc-<k$eVOWZu*9>S;sLsXC!mGPzZ0wj(V?y$Aor~%v45cgP-35p&}'
    '(u05do_EAXkEadRhV9ANvfSf>4toA1UN8`Jg*|9}y+Q;!=z&CT06Xou-F>Xw`p1I`NF=h^DLQBY0}^{|6hveX9o0i{+Y5GSO%j@Lv@u$2V~ciOgV&6^dx#NhVq<g(7f?ip?z<jMFrltNe<nsuPmOUw'
    '_bmo$GcKG4+tuu}!6lUo#vOS<V@$Wj?zg7KY*y$G`13nlDr?eU8yhyM&=_-WLCS55UO**n0t|R=fn7c5aOu$w$ky^lUWT$Z%n!7YfcpkrK@{|fFf1m4Qy^{(h6h+e19EJ@IE^Wh9+JVD*g*A&cI*WV'
    'QDc=gCSGIQrp8k&AJWX);Q?@vz$po&Qupj2VKlyrr&wyj9wqEPgppnBX@jLEkZ8iL*4QIW64*!y69OAF><>8LDpT$p*0k&tPltkMtf&F2!I&^!=K|3VtdT&hT0R)NsREWDOBzsYlYn*zj|Oy_z~>2@'
    'oCdDE#bU<j88p;Xyu%n><MT_zB!}dMs7ooZ(eMs)#!@+rhNObQb*ajPu#JM@4dEWFtFDCI+AsAGo1zT`B5Lks*`6ALmdNI=)?5~7vgRri)=}{%E}%c{FEEs<>{Ox$*yIFECQ!Q`WDbc-=Fi4^hDNjt'
    '<^p1XwzB@}AUO8S#w17fGLi_B<Ifi}t*CX%NmYt5hB4mY*4CBJPn1{<<*st_7Q1j~)D>QXsB*-T66^A`cV>dtHR~5WLtoawP>px>v*o4L#SCP7S_$_tZpA$UA*mhc8T!13xgZ==P*l~(-2z_P#ur^d'
    '{?(ujXvw~6IW8`IV_+|sA9%sXu$5O_ep`DlFcNxdjk;=L@M-h96kA5-<Rr0PuA{>4SD>&8G{nWgwy^$cOdO*nPJ^>T2Mrfk#X5AU<0+Y)Z*ZqUgj|fbs{*H-Rm=GiyQ32lEF*8nl?(SN&`E-8CK#Gf'
    'd~pUsdsDiv<24Sc4V?z6V>C{emyVO{$|SpJC!E$s0@lQAgw8HDgKTEnn%NxVTF$l$W`(A;t|5jh;uM&K+=XrC*ws%UoBRt()K6Z>d3u+7L^^1KuD}M`Mv`bvJd<eHWC(gD3>pF^qVFX}gT3K*9q%wW'
    'NVx*li6Te`oH!&V?a6BFgG9NGj#I-W7ur=<B%iuGMSsAgIG~ByS5$m3I{X6dhc~)RGoXu~m^gKEM`2DaN&O3k=%k`y5L7fE@frrAvZgK2wbaQNjm90-Huk&)a%ix?36bhuxln{t72#=1^9b05Cua%+'
    '52!G({08f7KycDqAhV{S<frn=A^Aa$4RFvv@JO}MW~c^NZEdFQLq&zg*nox_g0gNHU7bklatv?)EsuuU6y(!#(bR7w8gA`47OS9fTOg6QKy`^Ku%6_79X11~iMvHQfL9~|K-dcBk?qNnq(q8;iVX2q'
    'SAJGOlS2+#>n4$#3weWlMiN|C_-HI#J2;-X1X%^5_Qqv9@tmZsM(1Ce0o3u_D5)$=S2jb%u2Pr=6kpV<MdQdG;<$MXgN3$FA7+5-x2D)!IaE1Rk(6~RQdzu8PHBVHct?iq3#(B>^dT8mc%OnSg({Mi'
    'r|g8<kv$}fu?g+R?H=Mm(*)%t8iu4((iO=Y%MzVtnl9NN(5kA2*7Zjsg+b#;P;jHFF|<oAvV_|$jZ^!DB8_(>d3N9`3*EO|d0zxdUG!E6Mub2#M$K7`P0?k!h}<$Oj>a*Fdrq8|uhE97_YoJ2Q9;|='
    ';C2Db2*g;ww@b!@uCxR0D@falO1MRn5wB4a8mD+KJ?@OqGhIQ5T>Dw6(;gmV9%*10vds_UPbzwh3q6DW><u(wr+k;#fZ3yINQ74!h!1SEVt#NS>~Gc91(sYYQ^)&-D!-0pwd|^mH&PoYp(2pgf@N_-'
    'yHr-rr4GWWb%1pYcr6b?BI&@I6w2v18lF-QQbtsr(AihqT4IvB3c9aqZa^=D#R3~QqkL!jFk+fqRx}nxl{8adv?j?NY-7*4WqH&N&N}U4YteWh<q%CZ-tBQoFcS2$MiXmHC!KS)n3RkOdxIz*v|br^'
    '+<1%Wp;Ou$90RWn{E4TaA&a(Jr|1e!x+9yygLDs3RneG$<PtSe$Z!c&9XNpWu1G3XnGj7x(Mwh6pe~af)pPL77{+l`sCXnMa~K#D=Cq)CiiaT@lOjkPgY$>Ml4}iMJP581lFCVxZTL&Ujk;@`PNj;f'
    'Cb)+T*5q;_tSWaY+HoLmEf71BviYva3@~y)8iGJt!kT!%pB$scyCmRh^owsO+Ev)gu?Pi86}(o}K`%sNTVzh|d<;bMtX&nhC{b63pcqKIlok{KbsfE^`!1%|v`$z4wDV2}?nmE?)g;Y0@c~w@E*a~s'
    'CYmhbiwq(BHE~I0dnD#4BXSX{f%YL6LCcxagdl}c>UDLH84;0V`JxvfOawx6q0XTuFoQuFqSrb|-qx-SsjN4e5UQ{!Dq@!co`~giseojeQ<L<e5;#e&vL0gxL3+gGFxEj9B7wMY16JvZm#XYr7n@gc'
    'S3Acu#fWG~?cxpX3~-=v!6X9+cmRqmDr<M#GD)8%8Uy1);s#J&L6(5adSJZgQ<52WVF1rq{5^j1X@$`^Nz7UAf|GktVvp@XB+y`Z0LDQIBKLHhQjR;Us0Tyz)nsz^;RMs+rS7KSrU<8bB#&jf<l?d9'
    'aCGR7G*u`E>Y1?#O-v4u4)9JxXw{)pB<m{O*=t>FN>77tEMW(ll1*%_L`xImfdY@hoV!m7OF7u3a{=mv&JJK%ij*n1t09DCN<n5cI+~)pi6M$jilCv5PN^{ZNq=Cc`yoV-7Bj>}+=#oOiZ{k0WV*q{'
    'uy%jwLu520xJgj7g%XD#Rv?G3X$cTK$T-=?;{kb<qk-;4tkiEL{=O^i@LElxCatm43VN^(GNUG;4kgCL0X-hH(LJbc5Y>SQhhEy*IfZOMjSb<8yq}RRs2FTIfQpBd%Y{EN5XCxV>_BnT4Z&*SvaT>r'
    '@9W?;4ji(peLq%Mx2+22aW12;9EsPQ$u1)ojSI%@u>o8{784K7zdbS84bIa@_-5ofGTi2jG)(T;6}u-Uxidfna-<pg%Z$LjwZ#P#!Cra@4`fF&@(bQ6cZMARFYL7Mc<EyX6bd!Rz#F-|p{}r@5N^n}'
    'XuSvyWMpr0=DrOysH%`TBoLZHlsT{u`lj+Fa18d>Q%Y%EbPp=YnNkW*Asu-^#>vJdvTMH}FP@PY5m_K@k~8UwxJOqaLU2@%O-2Ua*Cw=AzBVMKd>U*lOitpk$VqNIkqEZZvZf2>*XJsbI99O>z=mee'
    'Ws!h6Khi-eJCpcybOX{yt3x1TYmuAH$jN!9XooaWMykiwfeTm3J3hcJ<RK87LC>P0CiW89zKqmwM*Jls(36p}cjD@~)19L(_hAF~Fbz8P0#ZS8D0l27^8y@z2QxOADApvwy2$orWQ?7VI1t9wXy^~g'
    'oQz@syQ^acP~{zT87dJnayA*6DT7t`iFdIxh)`ujvNVH^w1KTfy4o(u$u^U?H2WME&VV$|nR1d`7M6-^RYt@sBeIi`Q?knd7%tckM5yd%!cRW!Fg0u$-pFFL&i8|SjvT4bM7)UY#kzzILGt98b|R_H'
    '`)jaNByKX&{g!42jHm<F5PQfd`>;+bwCnK(E|^tIWCMvUP|{)-P#}<zYs*OG+3bNAhyr4~g%l8Sz|*`mAbI4sGIC=X0YB@{+995k5%RHV*iXbaGJ+Sm;cFcyWQ`NBh9*WhXbcK#F(iT<8PSxET8&F>'
    'L7fN(X2jvFG48M|L_adJS{Z?@j9_|36sH62cHo{4MF<_FMTZ2p#W(E^bqXB{C%V?ir$cPBLnN?+3DG5M(n4c*h)i_AZinnmhk-ieH9AbUg<;(xywf#oXGrX@)DA()4xyY5iM|ds1iHh@J0!z8M6Egm'
    'yE=qkI^?`Mpsqu{u|p!r?rMht+4hDtLFT7Jex^g5wL^TUL(Z^6WUK|kEPIRDkM;j7(qyf19dNZ7+tsj%`@B}3c6@4thx>~6xFY^;_Z9A2wy#IDgr%BHua0(w>`$yRvVJ>Uq3-Oy!CT16;T~-e^s|-?'
    'Mns~{?oIq!KbiMEuOlF+O0t5cI<tq75cWAFj>Qpc&5HA{*@o?F&PV+tO`2Hs0SJ3YxK?amwP=s1e`4u|wQOsyy60OMtKwQJ&ah%XmEgG!NIwuKmF<P?YTvQ{e(ImNLdYwzfW@wvxOIG@=X&6M$I%n7'
    '#3!P#WrkxeYeC8eSKjA5VOuz?h{KLJ;U2|3_lPrZvhc~h5YCCohIAr$OWJ@mNh}+~?qIBr*z3Agcr#tS{ZMwZ)voopcAS6PbMIQw0H139><tW3Xr`@K=G+m&w-Uz{MR9dq&9|IlN#PACywmE?|3KUh'
    '9AzYC5C=%Curf++ao@8|PfCVWVOOp<le#j;?MN*hDGj9{pd9Wg@s|3k;8S}P*v_0e=iD}B{*FoZnH%8;qh$7(J6+j^)Y9c?^h_>*N=q!kik49MxF>|X+;i1Eski4_FjehJJPh0^1lo-AYrse0itj?4'
    '*wvJkJtcL)MYH?FD|@KfTSZJJQMEXQRFT>hnZq?!qW_v4I*R5eZmpd|6L^Yqs6_J|-QVKgRg_v4F^`D2^`A%sq^QK1C+=qA3_}u%@A#CInbb4)PBfE9Z>i2jLZWV?^xQ~NiAuRT?n08p<A@DuJ4ya<'
    'R*g$t_E5LwsqT?)$9%d8W0Zc$xxSg^Ln>-WpUqHDT%1LF99{j4;(AH`p>S3rZMZBF{v`wXZk;7Rg&9g1;hgkevu7kfLL=y{L~c!zz2Xb$5n;P&r+w$@>UQFhkZft{-(@>zPE6L4frCbAi?pvL=e28&'
    'Pu>q>(PgC7q2k<Jx}xWP%)=yIIg_fEj%bVAMvx-0unceIiQ1(FW^eJDqy=*53l{KUTvGKQiIFDlpf*_=L~zkOd+0QWqGdFnfD9UuJ$KSs?2~)vnvRrNkz)N_jw_Dy{>fjivnYWp?N`&qy84l_h<zG1'
    '2m!y?J?GDTLG%are5<d@9#wi*nAHBN4e7H^qQkCWxDw51m+N|x36z-#Dq)@+3v|*Ce(eAO9rlR4*tOvdrK1z)oV)Utw^W;oaO(6?qcqL57upw%+e_NWevqcFV(l)AB%>se>bjb2fYcPdFU!hpfSi7U'
    '=ZPZ*@ry847k;7a?MLlbC){e+GFROO9zwdV@Lfd-;B+q9sD}yLDNj7&T#$oP1nI|N1vA=T%6!>Tl_WzYzRQIkM6tET6@~bHJ#mDuD8(o}@^RQZ?F-?U4@+Jh13dy{PNh8p!f0Pl^RI@W%pQ^K0{0!S'
    'gOY=5ntrnPYWA5qic=kDTh)_gNGcjQ2SnBEnrR;b=RLyfc*>d6Rz&e{K>A)+zJ-11d#+3U^xWB=>qVHruB6+ZYw0OB5HqoB#WpqJ10kTR9`P@`CiV|r>wD4$LSn#GH_d8f8*=m@`l;21_lX#8+UYI9'
    'n-xB4tHN0Wd2n!E(|)B1OS;ch>1QC_4%%_<zGi~hJ+6dw?5*Zi?{?h5h7i)mKwORWFj0l(Df~;CiARVrm%ZBMep*q?yeqRBCMn$`1v6no5bikXMC%%Qy~Q51qH&^If7)p;2<N&6N-C#;rkk#mz1~u?'
    'tChs-L$Vd^BkHX~8c0^K*x5B^Na?BxiPw)qKk<mTRnjj@FG%)Mo=9R;Mb3oYk&G1|QL0Plx@N4Z(4--Or8UHB;wH%@$zDlLNo?6C)PQx>6;0~iSzeh#I~K_-i_~oom)K2_PN5A~<d39WyV8&QapSb_'
    'l1p7T$tCTAB#-Dbr|GJvjam{vsh>EdX(syA(^hgUPgE*i6SYfHN&4kH@yH5o51gA*ns%17?b1?wG)iNRh0~oTNdxLxyfbLOq#sH1u5E|n|Mo-HxWhD-OFv%4-AOdh`%bcm?L~pIE7SvR-BvQZ=_bkJ'
    'QiyFtX_5n}IW42)kJl^r;!SBTm&5fW0n}3XcS%xBJxl(0Z<6hGu{VaHE&Hfdhb$H6HY<BH?dH(7lLU~|mE6#d(7tksEv^*r_d~(+KzbYKB@L2$Nt$IWvVG8A2(I2lGuoG?FB&0QrfH|R<NYXYLXDHh'
    'qC0xghO|#NmL7V}s@MEUfjz0Eqx{U;cT#m04mp#oetfKIlDE=#(u{Q~RM&H-q}_VbL$7_;DmVvv**#-ZearbYq;UG(tZM`WYhi4vXOziQE7sC-Zj4&keaH5Icbr4hs5jixzv$_0^(|+cINOGDpyBQ?'
    'HpSXEyK)yAQe#7GFnZH7c41ex<l5=k_2L5hgDk;LteQm+?3ofZaUT=qOrkzY)Clx6Sss^IS)N#?omhXESn8KpzMNRmjy>hhW?2`+Eu~h^_KYOh6>TzS*o#7%NvAWa;C4u+WXQeVO)EX<UD0Yk(Uq>0'
    '4?XeLlSg{K+mp*OSK4U~w8U_hCh?q#-E%FXt4yiYaSn{G*i6t*r}^~ijeF{=QxBp{!Uw^L4N^rW{q)?szSfF3|5~eVrqRiLnVKRK=c4?~J?h98nLF4GT2U%9(QG@)flhN~pPgpQ8Fn0zu_H4N)rS3O'
    '=FV}#Pq*?e`yu^wloAf-HCO%0=q<0@FYa>8r<z6)ej4#_DpZllN5YlwIH|W2r0om#oc<|oTH=b4y`B+Zo1wUXaPD<OjoEUPmYRt1WanSTgn8B@v9c0R$z_c=o!lgTOvA*Xoj8<lk!};`>3mAb$=E5+'
    'y8zNn?bZJ{6iLz&+gb&qntjV1Z?opZeu&9Tj?20yJ#?ZCT7zAqog&`&R@Z5N^NKud3t#k-+oDoRr(T?*9i(>7qR(#f9Xh=$i8_cX^i=)u-C8ogDtqlbD_Ko_*JnxoeuZ1vPe1uGPXEMAN8XhDY;-?J'
    '4il4oD$<V;Hr9d{si>#khPbU(_Sf(GiB3ofjDh!UJxn7K=h6kD!?vm>ebHz)*-xE{Hqj`IC-+U?PQ7W@B$G+8(Na2yqZ4lp^@!f}vGi2^>$=*%beU%EtEeVwmtGrIFqYdD+8(Di<AgEC^DwQnla!!O'
    '(Y4|N_CUIFEk=%O8qq(s40*&gi}WBRL!!iJbme@Kc#yo`kfNB83EtEm5f9=o>8ysbuHo8~@Jv~ei0wq|)tqO|y-t)8jQ6rKsAxKJsIH7m`V14fn6X5j@=H9!SNcgSnp8MZ&s-5>fUb)fIb?Bs;;EH#'
    'uQsjV7)zd4O+KQh#uCuPs?o$VMyXd+rzX`g8x=h?>P<EP-=glTNKrNAf3)G1GPx!dF%rwl_|hleVuXrk01}Hm6ORWZ)^nv^(L6@3cyK21SWM#ifEc$Lr?(j4WVu*ky;!+&uNl4PiJQa<v*@`d?P)|`'
    'wYN+Yyjq=GT7gvMEk;CrhK$1bxRq9&Qo*+3S~aPTk-B)QofYMzZhER!q+HhPGf(P)>lOBDjVMT6;EK-GwB=%4!nISB*p3r&C9{5oHi)rC^Bh*Lx%5mg)!Q%{+{+WMgqcQT@d}(|`IQ_iD^5rcm*sVd'
    'h2@FI0un1)6N_LIt9}#9)Dp||{4EwGCsxswK8b&h$O3NMvj@^S{dyLV`qMn>t!j+<=w2Aej5bG`zMbAhZ>(-jERVz7nsTMbl;wleS^PLo^iNIdoJ%Rq=qQh#P50GwFKb`4Ex7YqUg7<A<tiD{6zLb^'
    'c0cvsPyO^mdDpL5*NIMCk_=;!T`t+gFO+YLU<6fb_w}y$MI61l*SeP^agHEWH2riH9VW@HG|?F6!x#~Z%@YeeCoWi#Je;#jr?JSQ%or()jjSRe^S&jVw1I>7i4}Qv1x_+!p)5YLE36|{CfQrCd#%u_'
    'VsB`PnwrD{sl>{x#Ck8g2VdltG}DoasJYCg=r}rN(z4HvR7V>)Q!}zQ#_ma79VwZ<8|zf8CAgkNNadP2F8iS!#iCt6xC&D8z*#wj97?}~Rga1FXaNzf=*!z%Y!B_s^N@*kXo+=^iPd<C6-0?uc!^bI'
    'iIscNhMqWUj}vPd(Pvd=)pEA<e0|lZbP9OKdEyHs1|gr)ieMF1U^qA07vi7NfF4cG#6U}#&~dNZ%%@E*yFhCyvzEYm?hAyzK*l*e^d>yBf9@k`EHj6jY02kAI-$jqX;WqT1?Kz#PJfxTQg+W7vfdyk'
    '&7_;=*%IfiX3ia<7Z6fQ_k=V1z-rvYV$;MDZ|sPq9QUi2bRs>FO7Uf&BEd+jj3cpxHRK!P8!V(xEJ(){a~n9i@2qy*Ii)V#f!f2wqSnOoFNu|h6NJ}9${fXsU7^^X^1mlm>8IyTJVk2h#7&%YW<NO%'
    'g*#|fvaS?6$Q>vDW>PGD`Apx3MS-~2F7qj=y%XhB;_elEQbYB;&(unp`_+lAM5V-S&;EPu1-X^cB<DNkS%RlXX~8?h1NYInk|SnOc%zj{!gNJyb&dzls^NWVrde@ESWl8^oo3o{nffTRE-2HQ&9oIW'
    'rDdi)lWC7-+Bun4O=b={Gmf1r%1_!Stc6P~!m}$WxmHU`A?8>!?G5jZx!26viA)PK)28x%X!~X6{xY>gre&3Bn|VL9do#608Fwge$r511J~Qr=X+wGswDf#+GkC+XNTuF$qyFn@U5&<NOUf2%y-e+s'
    'na#{~uPfVhdBQF28OOQc8rLNQr3bkt2@jyIj@kT}GiKE>myu;zG3Sz5yONpFh}{{ceWBH@^>(ypI@(>C`ZQBtXJ+j)HE+l4Ovfx|mPJIn&St_ZM(LP|=uo_ld$jL$-w6MjKl{OYJ61k)tgh*p*XVFE'
    '%zCKV8?<W2nxD*Cg-oj^@XwuPKH9NO`^RZdcB9jec8W5gZc?FJ*1}~*BellppEO*H4k<AzVcYjtE%h!bmXw@YNpJQ*+$QaN7JrGG*e4}$s;h~9Rw&#@AK8YxSyS%O5-S*}3WstRSlgOd$O>v<59C(H'
    'd2%D`g1eToS`yB+vmPna7tZvcGkxLA2y<pU%KKz35Nl>Jf9f*sMH2O@PtAmTowN&DFR{lOr_8#h%xb7ikG{;DEy<ybE$2qI4cD90kJ@lVhYTy2m&_rr(GJY?WHSy8VF&v%Pf<n4uD;Aol91jgYj~YP'
    'y0NMz*(G`tr*!0?x}9WHlZpgm9YwCGUl`vG86}F+jtfhec}M-*4dSDYJW`8Cz@a^6-qDKd7$57HbMKgK?`UUss28^@cD!ZAwxj;)P}7d5gk(an%N?V09dXrllr1P2w`<~+JV^c6F?-T6`qwdz+R^f1'
    'Ei*<b<97Ja6I!azeuC&J`=_<m(YEPYK}21o3f6{oj74{h26v5*V)JiVIoZ+zx6;eufBl+~iIqLC*)HH*>zbW}S~I>d#x(5Vi1QlCubVacKx?*pEgvHPihm7ktx@p3##$r0MN2D-wl@bfv##w!dgu*R'
    '@@x3+oBhxJF->G++X1k(gr5}Dc!3kq3*(xpWPH?ZjYQ%T>(S$&ajkrM4gZ3y8nrWc++oK!4}2ZYT8?b31=f7ewj6g2ns=Deh=&7S#le9!W8|8><Jw_#tc`2JdMo@y*}eY{>qzL-21MHiv)6yv9FC`M'
    'talt25$3HQ%-Rb1*(HBr;x#dDW7U{DFV@He2PoTdf@6As5=$DG9io(6lOT?`LKX)Rk-cBhwq9$6dXp8kBdNk0sLi)$q>zCV;tF}eBnLtuVbG=*!0upUunX>D(h@uL4RYaXY*6~OYg}Q+9U*zN9Ep2a'
    'S57spZ&=L-IBJNsVnkbckLhMU<MbP@G7%A^rjf5!>J`fb_BqMHdTvF{*b1B{;)tNimdgRQiO^Qt#g1?=Ls)Fr!~xtk;D_BL5fNt81C3-|A+Oi6dQoiV4EVBhLKfkUz;N$Gh~A^a5$grVlll_Llk9+Y'
    'Y}#n&I_?}72O7)HHw}n~nBq#gyS=lD$Z2HzF)*H;Y&!Cq5Xoh8E|eU;YLav<zN>sbBRV2UG`>5S4oB(5FWjwqZ~{+jsrAiFl~1CfyyyYIdq7U&zcuI6sOLT?eBgkMQ%>!CQ5QLcH-U9D5et?1)<GcR'
    'xq<t_MP@Oih-i?k;GPX3JJG6fgk;`<jaoui$afTza_Lpb!YrZN@fOn1j>7tj9cP=>3HY@4eeHO)&e*gjMd^w4%$Ku>DW;Ld7@c@^AV>RlCYR8>G|mBorf9EM?6?yO66fDKagsi<s>H2Kb&=3rywYn*'
    'H9Hi!j1my>Q!6F$w*EZUIjy7j$@XlV`9dqg5;7X%P5;wF!F1*3ixSJ;VY00gXYwfzYog8GhZg2~3W(14q1OttsHK&v!h@t4vBSY<o_u0lApZ~YrF4_LfyM;g2C<u(Fyq2h3WPB^p(U|O`?ZwoCN>)~'
    '77Zo-*AkhHG<K3Al4S2B?JJ4aM6rf(8tnqcCQsGuvs+_nGZ|yl;<a_cP->k_B;;FH1I-XhLbA1wAwztVTvG4q*{QE`fi6ZSqw8Na97M6T?N%iL1JX9Mu!J8}(z#UR1iC`P2^g$pEmTG5W04j4jmAtT'
    'R;Z=IoTrl5nW8~LrqLwEP=i!CY$sY2LG%)3i6kI;$)uPx_}(?WgyAS=V70|sBTJ{(G^F+cZY5D#@sBvDaeHZ4A*d{wz+rkVKT8AiNkcX0*3u}6+Q;avGrMF`@91x|b!7a}c_I<D+UnXlEIVo>_}p5_'
    'Y+jFLmt9S}sU}609G~Q&-er6$(o6f$x&FwZ!CcO|knLkHT&xsZunp1Q=Ayz<lCVmZuea&Av{w8`8cCywG>yLbRI<%Poc&s1LZ@!mcNHIzks9X`ipiK2=8@c%6z)ey;o!fBsV3BQSXq^xOHRgqC$>ra'
    'f8f6Hoyh*Xb(!K@A+wDHRZCcn+H9@ExnT5R#RIKoD%sbrX>*!_|Lk^4=Ym)U0;FD+e3fSF*iTA=^%^jX&S+I6(Px;@GS=MYqqNclH2=YkEWOmlIufO0is`y+;dZQ5EBNaC-&V+QS;f(1`?z&9iu3eD'
    'oI<hh8pMss6zi5C%xhskRWdD-3&a&0Mk`80`bbHXsxYHv;Uo&ShE7+a9S3Wza}!KPNpkX}$uHGWyPQofK^wBx7=DNLrgrbDmUBRRp%Hm@BvHzL=Q}rdh|APzp^~}-txnn~MQQbpS?Y+o*m-mX%r=ub'
    '3a-=5Na@!59FzEF6mB^MxrU@PAJZC3eM;mFZu_*7Z@sH6_r6@n)Ws2L!%WETg}`<W3p0gxm%_ywB$p+NYnj7?6#U@IeW314+7)3*nuOvvL|`q;zH#HeZhZ6W;^Ii5i?IeLHgRsRt&w9ybazfbbq>3('
    '5k_PX7w4=A^Sg2%Hmt5x7$FQ9%J{G?-M*~c@lwNDwqladlIn54CWUq1yGPwqBg*P+NKI6B#pUbjKz~I@M-e8epM@y5%d=d{I{b~+UAye&B`wm>T5i*V^C)B5HEmfP;z4qst&_X|QY{K#(4w-rF{0(('
    'U+Ws7X~L$(HjM7E*D@_e?T=5eap|f3bg3$I3wyPDmyBS!_t6CNR%<MvN7Iz#;<p&e0|gSPjSnQ{?%|roiLREtnnH0j5!K1mmW@;i$;GX>u&QNmgT<1o8gZG3fFxh>5x<@vvJ>ak*Q)<zsq(??qFw{?'
    'rH1@5(!J?iYRk@S-H4o=UTv|xTY2<?%+tzk<2pN8H}v8%4c(@w&Q!blk!vFBr7%=I$p?2>=+ndxSq5tn5U3{QAQ~FiJX|HkCn88<D<8o9DJcRO*dYz-(J6-Cu94j-dt0oWin1fxQtxa$aNKTk`s;{^'
    'X`vXVQM?5rG!;RNuh7xOZ|FtT3as_6nJo;6FC2*b8exP-Lb+j;lQs{U0LzfKbg1EU&}{11F}fVNS%c$z#0J$2mL=+}US!GLZe^_3(l4~UR!|_9zp0$A-8}AGhSgMzbaRM_6#fcyL+cR_{FH)I_@I{D'
    '4*y_~fg_81)cz-l`oVpn>}r^d=XzFJQ<ABnEzpV>#<h0UUv@)H3eaOpwM<_|d3tB-G&sd8ggQi!u%b-p*Ftiq<ko44A%&?)Hjv%a`_g?0Nk-2wGmLv_)P6FQ6Fqf>UW7Dlao4$mN#Y#^&Qiz=iHaNn'
    'Nbwj2RO>b}#bfJMej9qw33edPvO*t~OTw1XBX_rY3MrCsYF**UG*Qr`lK`ppXml%`DyCB~snAmGUSJ(&gd}~jFB-RZ$f?{{?oUgTA(yC-CY2%p*Sq45a0z?t-LjWfi+H%)kKQ-4_Z^MMP%ST-5tI=-'
    '%ja%dHm=!SNB6F^8~5ymK{rb)cWZ`Xxz<fYl@yJx6=mq$QW_$L)p_iWYStraP0{&cJH<Q{C}}++B5R)yWkmNbs`4bF8VLgr2D#(MwK*a^!jy%G@Dt<*4*b`{xFJM`qQi1{MXAKTJh(8Ssr8l-v+4Y4'
    '@B8ljFJj;pbP=&lrGqesx^j(hT#6X6%oc{d*HFThy_t4b(T&#Up>1hPWU32W%fp`@=cNh0YEBH!L!EnhZd$lwl(}Ct<&!6E26y3GIKOor0=<#vj{!U17L3*KO&)&tOn|(s#2f@>B$9WfFcy=#cQ3k5'
    'p*OShu(+eDL$@YxDc_6sTylfib2C-=*dE1+$agn!n@eK`xf;b*(hxE4qWc<8^)zx(YWK#qmDQRXvLJFXD)SB^NFuIRe2KZqFxZtil40Ub{t#YZ=kZp`$lmuhMMzfB-^MN5X02Fb;gO{96kE#1@M;>5'
    '=(eJ3+)^8~6gp-PwSyx=0$Vnhj3lZ=6O^6Y@Ybnua9?$R+Rsih$z?KKL8UGf2CbbhYma^m%yfAahY_rX-cqB$3hkO9!swN=R$t;f9Y^sPPvdGW4PhTou8BxVp)^5L9g?nDi>RSX8DS&x1*21cQx(2z'
    'T|`Ar$Rp6Huu@k7#kmLyX{O#YWn*NUf_FL(64YbZ5+2e`B(EIt$q->O6uRs&smjSUl)Rk$3OaNwfk(Mo4Yp8G;{-=jY{@LX3>dlI*#$C<wT=jP%e{5E+_*MwOANXxp~Kq$O|Bi<73n8-4KF*p5!`CU'
    'VN>QJXWKQ8Bu;pBxezk97n?LIO22jfk^V@H0uOCJ1vENYGlT2sIx@gT-A7zO*`5?k4`rSshCF)iQ`A0clqBz=6)QGjw}sV7%fQ`uC(hcFT-qoF!WaeWBaYn^F;+P{gd*kUG_4q;S9nDNqgD_wQYo$H'
    '9coIc#(hLjS{2Puhuf|ww5JklPqi!TF5)T)(`FWlYTcKRfB@#32>u|}6R{g*p%c@q%COl!v}7~IQ8d3%!BiQ>+JMl1kqVHrU(>w7)Mz*&N6!6eI{!&}k<3n$`r((<(TIO4B2sT*<1uX04xTG@cUBL='
    'WXnE_R23s9A~1F1NfPRJcajxIi&&Va;0KZ87;$*gi8&XoLK2?PYSSw9_9Yc9l!x??&TFV^23OPY2zt-d*Pc667{nKfb#+zY3yH<nL-MW1I3xg5JLPW`&+SJ24i`(j?P1vLwh^g6D@4^4VVm4quU936'
    'Y*iOC*#(t*)!8*#<+7;rh?J<lrREqWgCumkxF^D13^{nxu#Nn?Vn6PBcOJ&~M1JdR)VV@wy0v&9ML9&?Pr8ypUsa1xvUDCzodS1tMC%Lx4RU7PZ44q%fXR8^w}$kn;sf$ds+^=e*e#Q=F3BG1cM13G'
    '0L4^gLwRDVbMuiqFh<^*PFx$YzS<RI>Kvs~)uV^AQ}4`8XDx>bCbo4d9~GTWeaIC#j*XDqyFJSgUt5T=Da9-)dAMFoM-OKx*;-{>BvD(>T7v=H>N8HL{#Sb?4)X`C2X30RV2{RwTloCu8tO~ykXxCB'
    'Np(b~$>$I@$%BqaV=B5bx|PB?yP*-5Bwh|9Ad9sT>*%yHZK8{LPO0@Adn!Il_DUB8xjeI#B2Xc@<RPOdeW`pd)W6~4X{KEmP?4D8!Ji1_*Y2f*bQKQ4Ul^1c@eD5ZnpB_!RN@{rof5{HuhOXlEsLi1'
    '(3)a29<Oz&F-SG4SBV_rYMk;Faxm~wRgzq$gqL=0829KRg;P^eH}qB#OQT?+;&Zd)hYqaIvvP79G>1N_6Kc09I|`?<3jLZrKoLn8V#Z_pRb)WZ=sLzzdkpVzTN;v5M<Y`L7YG?Jm&}b%tR2WcfXBI0'
    'WZ;`AL*vz0ij}$js!T)YHA91!y<`u^btLB8s6eJ3BQKNW1VrsiQ<t1l$|ciU(q?Ta+Eikk0|Q~bGEZqOYQ6>+!IHI2<Vq2Q9Jt!XX<RuI8TAo(qE*+2^XRIhS+P2Ds6shbr3^<>+eYXb*LyZyl`+&q'
    '*xp@~cPRoO`Xphskq4<u%yaOnHY~1@{%gY_k<hAJ4{}F5!qWtUXUMud6*eUW02?nV3#Uc_CUHvg{K0C4!RR#;UQriPRb@#j%zxG2^lK5#jdFx2&>P&sZMkKolFxUrmVg>cm?q-Es(?ry&F;n^jED=R'
    'sMKi2$Y<q<rjAZDq{eD3(lxDC6opz{DTNu_iuZ^^>+$x?Xm#s^EoH4JwunL4_r!8j;x{R|!_t-f*$@FJFXL3PN?G&Z1m-?+Qj)iJ&%F11(in=ncRk<voFXviB-%Lx*1lODWQyQ89aR?+?sKs_kK3zK'
    'scs{ll_NXs(VZdeI28hUu%va<sVfyty}L<aQn;{9ISM*b3D|k;$TKbOjZ9hcHVXeb-*;8fFjmE2PO80nqVb4zgvC79)5J7nNwq7OZ#;@$auKd@IxiyX*V=+Gu1@)Xk2&-*W?k9&5Mg1|kqU33=(2Wk'
    'A<9(mqlbXoD8p5qW8HduCV8O3Lv&2@HkF8ETnm?85#|(>B?TABj;0k!W>*mHWaLFOlL>4&9nSI*Q%t>kvJ4%kkU+_UL@v0LSFLE-mJM&hmCTX9%Cbh2o6eHg%zRQ$kM7#JS?ck)HWUN>tkKJ+oja<?'
    '<yPS#c-?MxgK~^QrmB<!c|uT8$Z9R(-<6xVsdeHSy<r6QC6|4Mwfl_tGw0IFGWq2ms~)ISg0>!HQhBv%d9)4Vl&Y?rw6bF-NKyH)CcAkMwpK5tDdp11c$ZpBA()#mhHKBTP>t4#%!Ro~D<ZkG(0E35'
    '@JM;^xJQLV<Xs58!9x|Hfl?&jMZk5~d0zM)#?|P2u2^I<dOUnAd6`r)&2F(Ps4dr6+Np~)#h|kB@SRyQF8{>+QjbANiuBm8F@jPqgPesrx2ZHi4^p+^PK_RSi~?fMStogzk>6v+Q;f&8HSSvso*I);'
    '?jik%7o~1iaM5~Xyzyj7Q{wE6?^7LheM8hd^zOSV5IDpGcVXSM=}T53>d{8mSWSfCyQ0v;&<|ft*?@6vI`E*3=wzQr3-;ltbRLUP&`@?<V&G7QpiDp&@})2^Rjt~40ZuiQ<ky3H4Sfj}^re6{mqLXm'
    '9Q3Nl>8Mn8Us+RbgC;e{+RKZW6m1*NgiAlUE4@-b+`7%IlqC^Rk_SEO;wv}>UU2BuD=V_P6bJdKh?+7zQBIGM_3ijG%458a)olxf0D5J1Ma%eAvJ>>C6xT{_Sf@yi=MpMUUR_AkG>RX%b>4VARLJg@'
    ';hZ$Oh;JL$Ic;c!6j7v+;d-}Ro8&%Vmpq}~D)2x0lzCiT{L{-~k@o97c&1=ka(AE=x;rmIbUB?}On79#ZOG&Til4UC9xC#bG#JkQ^qvS%2u8%HI%JPyG;zkD>B?c9<S_-$4EFT*DorXiC8bhFw$5|B'
    '5z;HUR|eA?d0-0mCYkQRH@$lRvTeI|E&Kz9RO(V2>+?xX$VgUb4UQK-1dzgc^y4Lw4lAjg##yh4pjYG7;WbrZUDDQGBajrCNMQ?1H3PNRvKF&*E!+wCf+{+Y=2C8)TVND541Rv6jiN<`W|G2hN(#G^'
    'Dx1CRLK?lIJTcVJN0CG8oeag=nG!#PhjHa-c@61Q2%4!WIWhhTM{$cZp0XTCF@kO_4wEQa3OlM;LxVGSog@4i4q%;2JTfamnc}#R`@lV&d-t`NoA(N%@S(~yyoMBiFBSjQLzHo(C`}M;<T^Z9sau9H'
    '$0!8%`XSG*$nH-~IT<rViR~m;ONpIwkZUUWO<smsNqLP3f7R}E4-p~~zYj|8mBemC;lh|n!(yvu<zB%kgj$oEyZCZS)0f<Gs-p_CR_>_nO4dr}+*+?E6=O9+xTjI4ri4I>vqoO57AL#>Fp(nsrPyk4'
    '$<S%dkuq$&mVySG7uTo|xbbKS|9A=`BP=e`>|6I(Ql2t`iOB^ZisvYpKkF*@Cps$B&ZGT2*s0Q|64t0aW;jGNB70E~L$Zw3HMJjV%V1;taUW1Ju&W$;A4)0vRXurqw8YQoB|AVji9li>Q(H-Q;q0AM'
    '7S&ttHAGE2Rk?b!I?h&B?ngCV>k;R#l5162+CxcL1gZ6Y_MmnxNQLNuqsHw;{&lLU<{j=y?Ls>B5j3g2+IuLv)TvBW^lpuJ#fFec+~x?F=SVkH!L-S%%7)N<wQEEVFO<w|vlbNr9)}#f0?|mO&8~S;'
    'gjYNHk(56k-}G}Gap*9IOF-Ae<C}>lICCV)>-QB_*LfB9MY2z%b8{&*ZuWScgiH*_X;dJ~m!hT7)S(G`62#yspj3ywH<tRZ&dVv?Dy%gxcb8o6)}B<4qcACQBVM&yN7Ylf8Ezu<eu}3F!zxO5qU=3t'
    'Y1`oX>>asD=tWtzC$Bvxn^r<&UT)cYEuI%Oc?4n#V2T{#Ol@0-goxzt5Jz8f@di6Tc$&tLM+{80f&MVpQq)7&MV+r^T02kLjB6glT#4bdYtyN}6t;U8@xnNc=?F@*Glmhn%VB-@CDziFcw1Kt=r)Qc'
    'd-pN*|6wX_h!dS%sl~0m%DAX41+0cuOIzs^Y3fu&;25>EwdxHb)Il58>&fe>PJfId+9t&4=sDmz>cr?9sg|iLu0ieQUmW?7FRAEU>mJMy?ssI*$B8@!FJKPzbt@-ix{?a)JwP_B96!x*{Lj7-)Vq;4'
    '`aH7Fy>r*Qi-Uf}S@KBZpbT#mT(@!Xs-Di^gu$J>3de(%a*N$w^s^sv21;c!OrRucvAUSWEd_n=!V2C~<q0UA71RN49f!zMSR*l+S$koC7^;cbuonz?4ScOUMi`e}9Y&`P`s?t&tCN+(z6}Ra0vjPz'
    'p6AhPt_#~ZZXTgnugxFaT}{5hO_D$ic`(Mg-8P~&Rg@vh$<aVGd%Kb)uDozF`*C2Molf;s!&!%MGem)ZoYqZV%;5D}t!FpAdaHJiV=WG>w>)L!p}UZT5ta4B9ku4tNpEEjWYned6Mvp`ZSbU;=M}4v'
    'l--KI-FcM1DYQ0v0>4v2LGd6DvrHayk-4qT^AB+nU6t`wxXw|D-<JT5M1@E1JQdMMl#FXB3}bhi)>4!{Q?E@2XcZ0-dwVed|21(YNfE?A4E)d>+ID&S|Hq)MRJm^uM8IsgEGbpzPNY2&g#fkewAv<R'
    'C+@+WP^G17x%i##)`?v(Zac9C2i{RvsRS_EAOwJ-ODZ`tj%aL)SO4HHSE?SVGtG&FgN^D`z0kGO<^}f+BfWvNR%kZ5P1%+6@dsY0WqNw{OH!Txr;cotbiu(*GB-h117s~LKmNXcdYcXpKId<}EQA9S'
    'u3A+eyJ4~}?_YA%a%K)RvyK}2qsB9g)=q4P;m#k?i~@x)Tj2I=xZ^Kn)7`AtP@7s#LTh#ZEOQWzsr|YF4i&LN_JI73deK4C+LKSp<R$e2jZ$yd<4d!!PeYE;fX+#hpxB3q;Re2*Owe*eB5+OAO_Ks}'
    'F}J3xHgmesA#9$$=O^#*aGDMX8pyWdeInJTvEG$^cW2b++D+QDfuwj0u*h%Al@m0?bSYdS)LZ6r_zBIPmLu_8((tktDl&yMv~SUsgMHHI2uZkoxPneHq&Zkm;U$V(xL^wIyDy}vA3{}dGMSe)VYtz2'
    'p1pgF>^nokI9!3&)Kyz;`&Sf9mypgE-Gg@)LWU}lB^*T>vyOYx>;AM1IiA~BHxRtN!ee?s@QztysQ?g8f67%Lp^$!9TstV6Zbdz~Xy;g&cV7b=F2;qmGcj!j`qF*sH#RV!)PUH+{>IVNfY?sWTP|g2'
    '%UvN?BfBaVzdR?a9<*Y=sf0pKMU~1t;<*m?7JX{Tba<sqvlc0oBw#);PkZ8atx%b&%}*e&@@g%D5S;gBgMfBy2F4A`H@rrJp{n{RohKWwmvb%GHeVc%3Zfddn7BUa=CopOllp2*rmj5)+tYmtJky|$'
    '%}o$@XyC(FH(uUP%?21-pKKboI}09lScNQGtN>5@2d+Gl5JHGOxnf5gnlYl_!d!o(3I^WJX|Ppj`hSqmA4^EB@B'
)


# ---------- 画面 ----------
TYPES = ['csv', 'txt', 'xlsx', 'geojson', 'json', 'zip', 'gpkg']
MAP = '🗺️ 地図'
PAGES = {'📋 データの中身': page_data, '🏠 住所から位置': page_geo, '🗺️ 地図': page_map, '🔲 メッシュ集計': page_mesh, '👥 人口と店': page_pop, '🌊 人の流れ': page_flow, '🛍️ 商店街・歩行者道路': page_street, '📍 近くの施設': page_near, '🚶 最短ルート': page_route, '⭕ 商圏': page_area, '🏙️ 区域ごと': page_poly, '🔥 密集エリア': page_dense, '🗾 地域マップ': page_bubble}
def open_files(files):
    """[(名前, 中身)] を読んで、今の表にする。2つ以上なら1つの表にまとめる"""
    got = []
    for name, raw in files:
        try:
            t, g = read_any(raw, name)
            if t.empty:
                raise ValueError('データの行がありません')
        except Exception as e:
            raise ValueError(f'{name}: {e}') if len(files) > 1 else e
        got.append((name, t))
    note = S.pop('osm_note', None)
    if len(got) > 1:
        t, note = merge_files(got)
        g = None   # 区域の形は、1つだけ選んだときに使う
    load(t, ' ＋ '.join(n for n, _ in got) if len(got) <= 3 else f'{got[0][0]} など{len(got)}ファイル')
    S.poly, S.msg = g, note
    if only_region(S.df):
        S.page = '🗾 地域マップ'


title_bar()
if START_DATA and 'df' not in S and not S.get('started'):   # 最初に開くデータ
    S.started = True
    _w = [START_DATA] if isinstance(START_DATA, str) else list(START_DATA)
    _x = [n for n in _w if n not in disk_names()]
    if _x:
        st.warning(f'最初に開くデータが、{DATA_DIR} フォルダに見つかりません: {"、".join(_x)}')
    else:
        try:
            open_files([(n, disk_read(n)) for n in _w])
        except Exception as e:
            st.warning(f'最初に開くデータを読み込めませんでした: {e}')
with st.expander('データを選ぶ', expanded='df' not in S):
    fs = st.file_uploader('いくつでも選べます。CSV・Excel・GeoJSON（OpenStreetMap など）・シェープファイル（zip）・e-Stat のメッシュ統計', type=TYPES, accept_multiple_files=True, key='main_up')
    st.caption('駅とラーメン屋のように、ちがうデータを2つ以上選ぶと、1つの表にまとめます。後からファイルを足すと、付けた列は消えて読み直しになります。')
    fid = tuple(f.file_id for f in fs)
    if fs and S.get('file_id') != fid:
        try:
            open_files([(f.name, f.getvalue()) for f in fs])
            S.file_id = fid
            st.rerun()
        except Exception as e:
            st.error(f'読み込めませんでした: {e}')
    mine = [n for n in disk_names() if disk_kind(n) == '開けるデータ']
    if mine:
        use = st.multiselect('置いてあるデータから選ぶ', mine, key='disk:use')
        if st.button('選んだデータを開く', disabled=not use):
            try:
                open_files([(n, disk_read(n)) for n in use])
                st.rerun()
            except Exception as e:
                st.error(f'読み込めませんでした: {e}')
    seen = [(k, [n for n in disk_names() if disk_kind(n) == k]) for k in ('人口', '従業者数', '駅', 'バス停', 'その他のメッシュ統計')]
    if any(v for _, v in seen):
        st.caption(f'{DATA_DIR} フォルダにあるもの: ' + '、'.join(f'{k}（{len(v)}個）' for k, v in seen if v) + '。必要なときに、自動で使います。')
    if st.button('サンプルデータで試す'):
        load(sample_main(), 'サンプル（架空の店舗データ）')
        S.poly = None
        st.rerun()
    if st.button('住所のサンプルで試す'):
        load(sample_addr(), 'サンプル（住所の表）')
        S.poly, S.page = None, '🏠 住所から位置'
        st.rerun()
    if st.button('都道府県のサンプルで試す'):
        load(sample_pref(), 'サンプル（架空の都道府県データ）')
        S.poly, S.page = None, '🗾 地域マップ'
        st.rerun()
    with st.form('paste', border=False):
        text = st.text_area('数値を貼り付ける', placeholder='東京都 120\n大阪府 85\n福岡県 60', help='Excel やスプレッドシートからのコピーも、そのまま貼れます')
        if st.form_submit_button('貼り付けた数値を使う') and text.strip():
            try:
                d = paste_table(text)
                load(d, '貼り付けた数値')
                S.poly = None
                if only_region(d):
                    S.page = '🗾 地域マップ'
                st.rerun()
            except Exception as e:
                st.error(f'読み込めませんでした: {e}')
with st.expander('店のデータをダウンロードする（OpenStreetMap）'):
    osm_guide()
with st.expander('駅・バス停をボタンで読み込む'):
    preset_box()
if 'df' not in S:
    st.info('緯度・経度、住所、都道府県名、メッシュコードのどれかの列があるデータを選ぶか、サンプルデータで試してください。')
    st.stop()
st.caption(f'{S.name}　{len(S.df):,}行 × {S.df.shape[1]}列')
with st.expander('位置に使う列'):
    LA, LO = locate(S.df, f'main{S.get("load_no", 0)}')   # データを替えたら、位置の列も選び直す
_k = np.isfinite(LA) & np.isfinite(LO)
S.box = [float(np.quantile(v[_k], q)) for v in (LA, LO) for q in (.005, .995)] if _k.any() else None   # 自動で読み込む範囲
BG = st.selectbox('地図の背景', MAPS, index=MAPS.index(MAP_STYLE) if MAP_STYLE in MAPS else 0)
_a, _b = st.columns([2, 1])
NAMES = _a.multiselect('地図に出す名前', ['駅名', '市区町村名', '町名'], default=[n for n in MAP_NAMES or [] if n in ('駅名', '市区町村名', '町名')], key='names', help='メッシュの表にも、「場所」（市区町村と町名）と「近い駅」が付きます')
NAME_N = _b.selectbox('名前の数', ['少なめ', 'ふつう', '多め'], index=1, key='name_n', help='「ふつう」と「多め」は、入りきらない名前を小さく出します（地図を拡大すると読めます）。「少なめ」は、重ならない名前だけです')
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
need(PAGES[page] in (page_data, page_geo, page_bubble) or (np.isfinite(LA) & np.isfinite(LO)).any(), '位置が読める行がありません。「データの中身」で列を確かめて、「位置に使う列」を選び直してください。住所の列があるときは、「住所から位置」で緯度・経度を付けられます。')
PAGES[page](S.df, LA, LO)
st.divider()
download(S.df, 'gis_data.csv', '今の表をCSVで保存')
