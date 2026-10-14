"""Exhaustive subset dynamic program for the ten-crossing pilot graph."""
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'twobridge'))
from le_geometry import peripheral, as_curve
from u_laurent_engine import compile_diagram, edges_of, evaluate, encode
from skein_store import digest

receipt = json.loads(Path(__file__).with_name('grid_receipt.json').read_text())
row = receipt['records'][0]
assert row['knot'] == '3_1' and row['core_power'] == 0
spec, unused = compile_diagram([as_curve(peripheral(3, 1, 0)[0])],
                               store=None, r3=200, beam=50)
edges = edges_of(spec)
assert digest(encode(evaluate(spec)[0])) == row['coordinate_sha256']
n = len(spec['order'])
assert n == row['crossings'] and n <= 16
cuts = [sum(bool(mask >> v & 1) and not (mask >> u & 1)
            for (v, _), ((u, _), _) in edges.items()) for mask in range(1 << n)]
best, parent = [n*4] * (1 << n), [None] * (1 << n)
best[0] = 0
for mask in range(1, 1 << n):
    for v in range(n):
        if mask >> v & 1:
            previous = mask ^ (1 << v)
            score = max(best[previous], cuts[mask])
            if score < best[mask]:
                best[mask], parent[mask] = score, v
mask, reverse_order = (1 << n) - 1, []
while mask:
    v = parent[mask]
    reverse_order.append(v)
    mask ^= 1 << v
result = {'knot': '3_1', 'slope': 'U', 'core_power': 0,
          'subsets_exhausted': 1 << n, 'crossings': n,
          'edges_with_winding': spec['edges'],
          'minimum_peak_edge_cut_over_all_orders': best[-1],
          'optimal_order': reverse_order[::-1],
          'baseline_peak_edge_cut': row['baseline']['peak_cut'],
          'baseline_is_globally_optimal_for_this_fixed_graph': best[-1] == row['baseline']['peak_cut'],
          'scope': 'fixed marked crossing graph; no claim about other projections with different crossings'}
path = Path(__file__).with_name('grid_exact_width.json')
if path.exists():
    raise FileExistsError(path)
path.write_text(json.dumps(result, indent=2)+'\n')
print(json.dumps({k: v for k, v in result.items() if k != 'edges_with_winding'}), flush=True)
