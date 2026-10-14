"""Four marked Reidemeister projection searches, then integer-grid layouts.

Unlike plain grid layout, these runs can change the crossing graph. They use
the production contractible-face R1/R2/R3 rules, retaining winding labels and
framing factors. Stop at the trefoil if no strict width improvement occurs.
"""
import copy
import json
from pathlib import Path
import sys
import time
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'twobridge'))
from grid_cost import layout, cut_profile
import graph_bracket as G
import relative_fusion as F
from le_geometry import peripheral, as_curve
from skein_store import digest
from u_laurent_engine import compile_diagram, encode, evaluate

curves = [as_curve(peripheral(3, 1, 0)[0])]
baseline, unused = compile_diagram(curves, store=None, r3=200, beam=50)
reference, baseline_stats = evaluate(baseline)
base_edges = {(v,h): ((u,k),(a,b)) for v,h,u,k,a,b in baseline['edges']}
baseline_width = cut_profile(base_edges, baseline['order'])
raw, loops = G.from_curves(curves)
metadata, loopcolors = F.component_metadata(curves, [1])
initial, factor = F.simplify_uncolored(raw, metadata)
records = []
for seed in (0, 1, 2, 3):
    start = time.perf_counter()
    edges, extra = G.level_simplify(initial, iterations=200, seed=seed)
    vertices = sorted({v for v,h in edges})
    ren = {v:i for i,v in enumerate(vertices)}
    edges = {(ren[v],h): ((ren[u],k),w)
             for (v,h),((u,k),w) in edges.items()}
    beam = G.crossing_order(edges, beam_width=50)
    coordinates, segments = layout(edges)
    sweeps = []
    for axis in (0,1):
        for sign in (1,-1):
            order = sorted(coordinates, key=lambda v:(sign*coordinates[v][axis],
                                                      coordinates[v][1-axis],v))
            sweeps.append({'axis':axis, 'sign':sign, 'order':order,
                           **cut_profile(edges,order)})
    best = min(sweeps,key=lambda x:(x['peak_cut'],x['cut_area']))
    spec = copy.deepcopy(baseline)
    spec.update(edges=[[v,h,u,k,*w] for (v,h),((u,k),w) in sorted(edges.items())],
                loops=loops, factor=encode((factor*extra).d), order=best['order'])
    actual, stats = evaluate(spec)
    assert actual == reference
    row = {'seed':seed, 'r3_iterations':200, 'crossings':len(vertices),
           'beam_profile':cut_profile(edges,beam), 'best_grid_sweep':best,
           'grid_sweeps':sweeps, 'grid_segments':[[list(a),list(b)] for a,b in segments],
           'graph_sha256':digest(G.canonical(edges)),
           'full_generic_coordinates_equal':True, 'stats':stats,
           'total_search_layout_evaluate_seconds':time.perf_counter()-start,
           'strict_grid_width_improvement':best['peak_cut']<baseline_width['peak_cut']}
    records.append(row)
    print(json.dumps({k:v for k,v in row.items() if k not in ('grid_segments','grid_sweeps')}),flush=True)
result = {'knot':'3_1', 'slope':'U', 'core_power':0,
          'baseline_profile':baseline_width, 'baseline_stats':baseline_stats,
          'source_graph_sha256':digest(G.canonical(base_edges)),
          'records':records,
          'distinct_output_graphs':len({r['graph_sha256'] for r in records}),
          'any_strict_width_improvement':any(r['strict_grid_width_improvement'] for r in records),
          'decision':'stop at first knot without a width improvement',
          'scope':'four production marked R1/R2/R3 searches and four grid sweeps per output; not an exhaustive projection search'}
path = Path(__file__).with_name('grid_projection_search.json')
if path.exists():
    raise FileExistsError(path)
path.write_text(json.dumps(result,indent=2)+'\n')
