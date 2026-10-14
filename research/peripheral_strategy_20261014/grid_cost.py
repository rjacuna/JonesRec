"""Fail-fast orthogonal integer-grid layout of the marked trefoil U graph.

Winding labels, loop factors, ribbon ports and all crossings are retained.
The new drawing is a layout, not a rewrite of the marked graph. Compare
four straight grid sweeps with the existing optimized graph contraction.
Only a strict width improvement permits this pilot to continue.
"""
import copy
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'twobridge'))
import spherogram
from spherogram.links.orthogonal import OrthogonalLinkDiagram
import graph_bracket as G
from le_geometry import peripheral, as_curve
from k811_longitude_first_jet import basis
from u_laurent_engine import compile_diagram, edges_of, evaluate, encode
from skein_store import digest


class MarkedCrossing(spherogram.Crossing):
    def __init__(self, label):
        super().__init__(label)
        self.source_rotation = 0

    def rotate(self, s):
        super().rotate(s)
        self.source_rotation = (self.source_rotation + s) % 4


def cut_profile(edges, order):
    done = set()
    cuts = []
    for v in order:
        done.add(v)
        cuts.append(sum(u not in done for (w, _), ((u, _), _) in edges.items()
                        if w in done))
    return {'peak_cut': max(cuts, default=0), 'cut_area': sum(cuts)}


def layout(edges):
    crossings = [MarkedCrossing(v) for v in range(len(edges) // 4)]
    for (v, h), ((u, k), _) in edges.items():
        crossings[v][h] = crossings[u][k]
    link = spherogram.Link(crossings)
    rotations = {c.label: c.source_rotation for c in crossings}
    # Check every source ribbon port, not just the unlabelled graph.
    for (v, h), ((u, k), _) in edges.items():
        c, j = crossings[v].adjacent[(h - rotations[v]) % 4]
        assert (c.label, j) == (u, (k - rotations[u]) % 4)
    drawing = OrthogonalLinkDiagram(link)
    rep = drawing.orthogonal_rep()
    positions = rep.basic_grid_embedding()
    # OrthogonalRep also contains dummy edges used only for rectangularization.
    segments = [(positions[e.tail], positions[e.head])
                for e in rep.edges if e not in rep.dummy]
    for a, b in segments:
        assert a != b and ((a[0] == b[0]) ^ (a[1] == b[1]))
        assert all(int(v) == v for p in (a, b) for v in p)
    coordinates = {c.label: tuple(map(int, positions[c]))
                   for c in drawing.link.crossings}
    assert set(coordinates) == set(range(len(crossings)))
    # Replay every subdivided source edge through degree-two bends.
    copied = {c.label: c for c in drawing.link.crossings}
    from spherogram.links.links_base import Crossing
    for (v, h), ((u, k), _) in edges.items():
        c, j = copied[v].adjacent[(h - rotations[v]) % 4]
        seen = set()
        while not isinstance(c, Crossing):
            assert c not in seen
            seen.add(c)
            c, j = c.adjacent[1 - j]
        assert (c.label, j) == (u, (k - rotations[u]) % 4)
    return coordinates, segments


def run():
    records = []
    p, b = 3, 1
    points = peripheral(p, b, 0)[0]
    for power in range(2):
        start = time.perf_counter()
        spec, _ = compile_diagram([as_curve(points)] + basis(power),
                                  store=None, r3=200, beam=50)
        baseline_compile = time.perf_counter() - start
        edges = edges_of(spec)
        start = time.perf_counter()
        coordinates, segments = layout(edges)
        layout_seconds = time.perf_counter() - start
        baseline = cut_profile(edges, spec['order'])
        candidates = []
        for axis in (0, 1):
            for sign in (1, -1):
                order = sorted(coordinates,
                               key=lambda v: (sign * coordinates[v][axis],
                                              coordinates[v][1-axis], v))
                candidates.append({'axis': axis, 'sign': sign, 'order': order,
                                   **cut_profile(edges, order)})
        best = min(candidates, key=lambda r: (r['peak_cut'], r['cut_area']))
        # This is a genuine exact quantum computation with all puncture variables.
        start = time.perf_counter()
        reference, stats = evaluate(spec)
        baseline_evaluate = time.perf_counter() - start
        grid_spec = copy.deepcopy(spec)
        grid_spec['order'] = best['order']
        start = time.perf_counter()
        actual, grid_stats = evaluate(grid_spec)
        grid_evaluate = time.perf_counter() - start
        assert reference == actual
        row = {'knot': '3_1', 'slope': 'U', 'core_power': power,
               'crossings': len(coordinates), 'baseline': baseline,
               'best_grid': best, 'grid_sweeps': candidates,
               'baseline_compile_seconds': baseline_compile,
               'layout_seconds': layout_seconds,
               'baseline_evaluate_seconds': baseline_evaluate,
               'grid_evaluate_seconds': grid_evaluate,
               'baseline_stats': stats, 'grid_stats': grid_stats,
               'grid_coordinates': {str(v): list(pos) for v, pos in coordinates.items()},
               'grid_segments': [[list(a), list(b)] for a, b in segments],
               'marked_port_edge_replay_passed': True,
               'winding_labels_retained': True, 'full_generic_coordinates_equal': True,
               'coordinate_sha256': digest(encode(reference)),
               'strict_width_improvement': best['peak_cut'] < baseline['peak_cut'],
               'candidate_total_seconds': baseline_compile + layout_seconds + grid_evaluate,
               'baseline_total_seconds': baseline_compile + baseline_evaluate}
        records.append(row)
        print(json.dumps(row), flush=True)
        if not row['strict_width_improvement']:
            break
    result = {'schema': 'categorical-grid-pilot-v1', 'records': records,
              'decision': 'stop at first column without strict width improvement',
              'scope': 'integer orthogonal reembedding and four sweep orders of the same marked graph; no grid isotopy search',
              'production_sources_modified': False}
    path = Path(__file__).with_name('grid_receipt.json')
    if path.exists():
        raise FileExistsError(path)
    path.write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    run()
