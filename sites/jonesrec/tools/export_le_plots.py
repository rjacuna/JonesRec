"""Export JonesRec's native knot panel and paper net for the Rolfsen table.

Run with sage -python after export_table.py. Only geometry is requested. The
named-knot recognizer and stored two-bridge presentations match Knot.plot_diagram.
"""
from concurrent.futures import ProcessPoolExecutor
import json
import math
from pathlib import Path
import re
import sys
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[3]
ASSETS = Path(__file__).resolve().parents[1] / "dist" / "assets"
sys.path.insert(0, str(ROOT))

from jonesrec import _worker
from jonesrec.visualization.box._box_diagrams import BoxDiagrams
from jonesrec._geometry import geometry
from jonesrec._receipts import DEFAULTS

SVG = "http://www.w3.org/2000/svg"
ET.register_namespace("", SVG)
NUMBER = re.compile(r"-?\d+(?:\.\d+)?")


def tag(name):
    return f"{{{SVG}}}{name}"


def presentations():
    entries = (ASSETS / "table/index.js").read_text().split("=", 1)[1]
    for entry in json.loads(entries.strip().rstrip(";")):
        name = entry["id"]
        if name == "0_1":
            continue
        if name in DEFAULTS:
            receipt = ROOT / DEFAULTS[name]
            pair = json.loads(receipt.read_text())["design"]["geometry"]["presentation"]
        else:
            try:
                pair = geometry(name)["presentation"]
            except ValueError as error:
                if str(error) != "automatic geometry currently requires a two-bridge knot or a two-strand torus braid":
                    raise
                continue
        yield name, pair


def compact_number(match):
    number = match.group()
    return number.rstrip("0").rstrip(".") if "." in number else number


def site_svg(source, name, pair, view):
    """Retain the native plot geometry while fitting it to a web viewport."""
    source = ET.fromstring(source)
    if view == "box":
        # The native knot panel is a group translated under a notebook header.
        elements = list(source.find(tag("g")))
    else:
        elements = list(source)
    output = ET.Element(tag("svg"), {"style": "font-family:system-ui,sans-serif"})
    ET.SubElement(output, tag("title")).text = f"{name}, Lê’s {view} for b({pair[0]},{pair[1]})"
    points = []
    group = previous_style = None
    for element in elements:
        if element.tag == tag("text"):
            if view == "box" and element.text in ("Top face", "Front face", "Back face"):
                x, y = float(element.get("x")), float(element.get("y"))
                points.extend([(x - 42, y - 16), (x + 42, y + 4)])
                output.append(element)
                previous_style = None
            continue
        if element.tag not in (tag("path"), tag("polygon")):
            continue
        prop = "d" if element.tag == tag("path") else "points"
        coords = list(map(float, NUMBER.findall(element.get(prop))))
        pairs = list(zip(coords[::2], coords[1::2]))
        if view == "net" and pairs == [(230, 202), (280, 202)]:
            continue  # PaperNet's print ruler.
        points.extend(pairs)
        element.set(prop, NUMBER.sub(compact_number, element.get(prop)))
        if view == "box" and element.get("stroke-width") == "4.5":
            # The box has p parallel surface strands. Keep the gaps visible
            # at the atlas scale, including for high-determinant knots.
            element.set("stroke-width", f"{min(4.5, 22 / pair[0]):.3g}")
        if element.tag == tag("path"):
            # Stroke properties are inherited. Keep individual paths so that
            # overlapping translucent strokes composite as in the notebook.
            style = {k: v for k, v in element.attrib.items() if k not in ("d", "opacity")}
            if style != previous_style:
                group = ET.SubElement(output, tag("g"), style)
                previous_style = style
            for key in style:
                del element.attrib[key]
            group.append(element)
        else:
            previous_style = None
            output.append(element)
    if not points:
        raise ValueError(f"Empty {view} plot for {name}")
    xs, ys = zip(*points)
    pad = 14 if view == "box" else 4
    left, top = math.floor(min(xs)) - pad, math.floor(min(ys)) - pad
    width, height = math.ceil(max(xs)) + pad - left, math.ceil(max(ys)) + pad - top
    output.attrib.update(viewBox=f"{left} {top} {width} {height}", width=str(width), height=str(height))
    return ET.tostring(output, encoding="utf-8")


def export(item):
    name, pair = item
    data = _worker.diagram_geometry({"geometry": {"presentation": pair}, "descriptor": {"name": name}, "basis": 0})
    plots = BoxDiagrams(data)
    paths = {}
    for view in ("box", "net"):
        native = plots.panel("knot", view=view, face_labels=False)
        svg = site_svg(native.svg(), name, pair, view)
        target = ASSETS / "le" / f"{name}-{view}.svg"
        target.write_bytes(svg)
        paths[view] = f"assets/le/{target.name}"
    return name, paths


if __name__ == "__main__":
    destination = ASSETS / "le"
    destination.mkdir(exist_ok=True)
    jobs = list(presentations())
    print(f"Exporting {len(jobs)} native Lê presentations", flush=True)
    with ProcessPoolExecutor(max_workers=4, initializer=_worker.setup) as pool:
        records = dict(pool.map(export, jobs))
    (destination / "index.js").write_text("window.JRLePlots=" + json.dumps(records, separators=(",", ":")) + ";\n")
