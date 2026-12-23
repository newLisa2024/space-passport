"""Собирает gift/data/sky.json и gift/data/cities.json.

Источники (скачать заранее):
  stars.6.json, constellations.lines.json, constellations.json, starnames.json
      из https://github.com/ofrohn/d3-celestial (папка data, лицензия BSD-3)
  cities15000.txt и русские строки alternateNamesV2.txt
      из https://download.geonames.org/export/dump/ (лицензия CC BY 4.0)

Запуск: python build_data.py <папка d3-celestial/data> <cities15000.txt> <ru_names.tsv> <папка gift/data>
ru_names.tsv это строки alternateNamesV2.txt, где третья колонка равна "ru".
"""
import json
import sys

RU_STARS = {
    32349: "Сириус", 30438: "Канопус", 69673: "Арктур", 91262: "Вега", 24608: "Капелла",
    24436: "Ригель", 37279: "Процион", 27989: "Бетельгейзе", 7588: "Ахернар", 97649: "Альтаир",
    21421: "Альдебаран", 80763: "Антарес", 65474: "Спика", 37826: "Поллукс", 113368: "Фомальгаут",
    102098: "Денеб", 49669: "Регул", 11767: "Полярная", 36850: "Кастор", 71683: "Альфа Центавра",
}
EN_CHECK = {
    32349: "Sirius", 30438: "Canopus", 69673: "Arcturus", 91262: "Vega", 24608: "Capella",
    24436: "Rigel", 37279: "Procyon", 27989: "Betelgeuse", 7588: "Achernar", 97649: "Altair",
    21421: "Aldebaran", 80763: "Antares", 65474: "Spica", 37826: "Pollux", 113368: "Fomalhaut",
    102098: "Deneb", 49669: "Regulus", 11767: "Polaris", 36850: "Castor", 71683: "Rigil",
}
NEAR = {"RU", "BY", "KZ", "UA", "UZ", "KG", "AM", "AZ", "GE", "MD", "TJ", "TM", "LV", "LT", "EE"}


def ra(lon):
    return lon + 360 if lon < 0 else lon


def build_sky(src, out):
    stars = json.load(open(f"{src}/stars.6.json", encoding="utf-8"))["features"]
    names = json.load(open(f"{src}/starnames.json", encoding="utf-8"))
    flat, named = [], []
    for s in stars:
        lon, dec = s["geometry"]["coordinates"]
        mag = s["properties"]["mag"]
        try:
            bv = float(s["properties"]["bv"])
        except (TypeError, ValueError):
            bv = 0.6
        flat += [round(ra(lon) * 100), round(dec * 100), round(mag * 10), round(bv * 10)]
        hip = s["id"]
        if hip in RU_STARS:
            got = names.get(str(hip), {}).get("name", "")
            if not got.startswith(EN_CHECK[hip]):
                raise SystemExit(f"HIP {hip}: в каталоге '{got}', ждали {EN_CHECK[hip]}")
            named.append([RU_STARS[hip], round(ra(lon), 2), round(dec, 2)])
    if len(named) != len(RU_STARS):
        raise SystemExit("не все яркие звёзды найдены")
    lines = []
    for c in json.load(open(f"{src}/constellations.lines.json", encoding="utf-8"))["features"]:
        for path in c["geometry"]["coordinates"]:
            for a, b in zip(path, path[1:]):
                lines += [round(ra(a[0]) * 100), round(a[1] * 100), round(ra(b[0]) * 100), round(b[1] * 100)]
    cons = []
    for c in json.load(open(f"{src}/constellations.json", encoding="utf-8"))["features"]:
        lon, dec = c["geometry"]["coordinates"]
        cons.append([" ".join(c["properties"]["ru"].split()), round(ra(lon), 1), round(dec, 1), int(c["properties"]["rank"])])
    json.dump({"stars": flat, "named": named, "lines": lines, "cons": cons},
              open(f"{out}/sky.json", "w", encoding="utf-8"), ensure_ascii=False, separators=(",", ":"))
    print("stars", len(flat) // 4, "segments", len(lines) // 4, "constellations", len(cons))


def build_cities(cities_txt, ru_tsv, out):
    ru = {}
    for line in open(ru_tsv, encoding="utf-8"):
        p = line.rstrip("\n").split("\t")
        p += [""] * (10 - len(p))
        gid, name = int(p[1]), p[3]
        if p[6] == "1" or p[7] == "1":          # разговорное или историческое
            continue
        score = (2 if p[4] == "1" else 0) + (0 if p[5] == "1" else 1)
        if gid not in ru or score > ru[gid][0]:
            ru[gid] = (score, name)
    rows, zones = [], []
    for line in open(cities_txt, encoding="utf-8"):
        p = line.rstrip("\n").split("\t")
        gid, en, lat, lon, code, cc, pop, tz = int(p[0]), p[1], float(p[4]), float(p[5]), p[7], p[8], int(p[14]), p[17]
        if code == "PPLX" or not (cc in NEAR or pop >= 100000 or code == "PPLC"):   # PPLX это районы городов
            continue
        if gid not in ru and cc not in NEAR and pop < 300000:
            continue
        if tz not in zones:
            zones.append(tz)
        rows.append((pop, [ru[gid][1] if gid in ru else en, en, cc, round(lat, 2), round(lon, 2), zones.index(tz)]))
    rows.sort(key=lambda r: -r[0])
    json.dump({"zones": zones, "cities": [r[1] for r in rows]},
              open(f"{out}/cities.json", "w", encoding="utf-8"), ensure_ascii=False, separators=(",", ":"))
    print("cities", len(rows), "zones", len(zones), "without ru name", sum(1 for r in rows if r[1][0] == r[1][1]))


if __name__ == "__main__":
    src, cities_txt, ru_tsv, out = sys.argv[1:5]
    build_sky(src, out)
    build_cities(cities_txt, ru_tsv, out)
