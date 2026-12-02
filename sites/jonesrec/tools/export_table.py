"""Render the knots in the Rolfsen table from the atlas's signed planar diagrams.

Run after export_records.py and export_knots.py with sage -python.
The 55 original JonesRec stills are reused, including their handedness.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import json
from pathlib import Path
import re
import tempfile
import zlib

import numpy as np
from PIL import Image
from sage.all import Link

import export_knots

ASSETS = Path(__file__).resolve().parents[1] / "dist" / "assets"
TABLE = ASSETS / "table"


@lru_cache(maxsize=None)
def shard(name):
    return json.loads(zlib.decompress((ASSETS / "records" / (name + ".bin")).read_bytes()))


def planar_map(pd):
    """An unoriented signed planar diagram up to relabeling of the darts.

    The next dart gives the cyclic order at the crossing; twin joins the ends
    of an arc. Even and odd darts belong to the under- and overpass respectively.
    The cyclic order distinguishes a diagram from its reflection.
    """
    ends = {}
    for crossing, row in enumerate(pd):
        for position, arc in enumerate(row):
            ends.setdefault(arc, []).append(4 * crossing + position)
    if any(len(pair) != 2 for pair in ends.values()):
        raise ValueError("An arc in the planar diagram does not have two ends")

    def rooted(start):
        darts = [start]
        label = {start: 0}
        signature = []
        for dart in darts:
            crossing, position = divmod(dart, 4)
            turn = 4 * crossing + (position + 1) % 4
            a, b = ends[pd[crossing][position]]
            twin = a + b - dart
            for following in (turn, twin):
                if following not in label:
                    label[following] = len(darts)
                    darts.append(following)
            signature.append((position % 2, label[turn], label[twin]))
        if len(darts) != 4 * len(pd):
            raise ValueError("The crossing graph is disconnected")
        return tuple(signature)

    return min(rooted(start) for start in range(4 * len(pd)))


def projected_diagram(curve):
    crossings = export_knots.projected_crossings(curve, stride=5)
    events = sorted(t for u, o, _ in crossings for t in (u, o))
    index = {time: i for i, time in enumerate(events)}
    pd = []
    for under, over, det in crossings:
        u, v = index[under], index[over]
        before = (v - 1) % len(events)
        left, right = (before, v) if det > 0 else (v, before)
        pd.append([(u - 1) % len(events), left, u, right])
    return pd


def knot_info(ht):
    match = re.fullmatch(r"K(\d+[an])(\d+)", ht)
    size, row = shard("catalog")["shardSize"], int(match[2]) - 1
    return shard(f"k{match[1]}-{row // size}")[row % size][7]


def render_one(item):
    from matplotlib import pyplot

    name, ht, crossings, _ = item
    if crossings:
        pd = knot_info(ht)[1]
        figure = Link(pd).plot(gap=export_knots.GAP).matplotlib(figsize=[6, 6], axes=False)
        try:
            curve, count = export_knots.standard_curve(figure.axes[0])
        finally:
            pyplot.close(figure)
        if crossings != count or planar_map(pd) != planar_map(projected_diagram(curve)):
            raise ValueError(f"The projected spatial curve does not reproduce the diagram of {name}")
        angle = np.radians(16)
        rotation = np.array([[np.cos(angle), -np.sin(angle)], [np.sin(angle), np.cos(angle)]])
        curve[:, :2] = curve[:, :2] @ rotation.T
        radius = .115
    else:
        t = np.linspace(0, 2 * np.pi, 3200, endpoint=False)
        tilt = np.radians(37)
        curve = np.column_stack((np.cos(t), np.cos(tilt) * np.sin(t), np.sin(tilt) * np.sin(t)))
        radius = .105
    # Use the original tube lighting, depth test, camera framing and colors. The
    # full-size intermediate is temporary; the atlas needs one small still.
    with tempfile.TemporaryDirectory() as tmp:
        export_knots.OUT = Path(tmp)
        export_knots.render_tube(name, curve, radius)
        with Image.open(Path(tmp) / f"{name}-ribbon.webp") as image:
            thumbnail = image.resize((300, 300), Image.Resampling.LANCZOS)
            thumbnail.save(TABLE / f"{name}.webp", quality=78, alpha_quality=72, method=5)
    return name


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--index-only", action="store_true", help="reuse the existing stills")
    args = parser.parse_args()
    TABLE.mkdir(exist_ok=True)
    existing = {r["knot"]: r["ribbon"] for r in json.loads((ASSETS / "knots/manifest.json").read_text())
                if r.get("ribbon") and (ASSETS / "knots" / r["ribbon"]).is_file()}
    rows = sorted(shard("catalog")["small"], key=lambda r: tuple(map(int, r[0].split("_"))))
    fields = shard("catalog")["fields"]
    bridge, geometry = (fields.index(key) for key in ("Bridge index", "Geometric type"))
    index = []
    for name, ht, n, alternating in rows:
        values = knot_info(ht)[0] if n else ()
        image = "assets/knots/" + existing[name] if name in existing else f"assets/table/{name}.webp"
        index.append(dict(id=name, crossings=n, twoBridge=bool(n and values[bridge] == "2"),
                          alternating=alternating, hyperbolic=bool(n and values[geometry] == "hyperbolic"), image=image))
    if len({x["id"] for x in index}) != len(index):
        raise ValueError("Duplicate Rolfsen label in catalogue")
    if not args.index_only:
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            for name in pool.map(render_one, [r for r in rows if r[0] not in existing]):
                print(name, flush=True)
    for entry in index:
        if not (ASSETS.parent / entry["image"]).is_file():
            raise FileNotFoundError(entry["image"])
    (TABLE / "index.js").write_text("window.JRTable = " + json.dumps(index, indent=2) + ";\n")
    print(f"{len(rows)} table entries, {len(existing)} existing spatial stills.")


if __name__ == "__main__":
    main()
