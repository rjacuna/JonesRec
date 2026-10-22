"""Reproduce the source-side witness; this refutes a universal identification.

No Sage, linking projection, floating-point calculation or assumed isotopy is
used. Run from any directory with Python 3. The source hash is saved because
the Lean theorem proves the rational collision, not the Python interpreter.
"""
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "twobridge"))
from le_geometry import knot, shrunk


def main():
    points, _ = knot(1997, 1)
    assert points[-1] == (F(1), F(1), F(0))
    assert points[0] == (F(1), F(1), F(1))
    assert points[19] == (F(997, 999), F(1), F(1))
    moved = shrunk(points)
    assert moved[19] == (F(1), F(1), F(1999, 2000))
    assert 0 < moved[19][2] < 1
    encode = lambda p: [str(x) for x in p]
    source = ROOT / "twobridge/le_geometry.py"
    result = {
        "schema": "jonesrec.peripheral-obstruction.v1",
        "source": str(source.relative_to(ROOT)),
        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "presentation": [1997, 1],
        "vertex_count": len(points),
        "vertex_index": 19,
        "original_vertex": encode(points[19]),
        "shrunk_vertex": encode(moved[19]),
        "knot_closing_edge": [encode(points[-1]), encode(points[0])],
        "collision": "shrunk vertex lies strictly inside the original knot closing edge",
        "formal_theorem": "JonesRec.SkeinUV.PeripheralObstruction.contains_collision",
        "scope": "source enumeration audited by Python; rational collision proved in Lean",
    }
    destination = Path(__file__).with_name("peripheral-obstruction-2026-10-21.json")
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2), flush=True)


if __name__ == "__main__":
    main()
