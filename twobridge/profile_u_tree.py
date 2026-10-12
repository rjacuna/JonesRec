"""Separate Python-allocation profiles; timings are not speed benchmarks.

tracemalloc excludes native Sage/Singular allocations; this is not total RSS.
"""
import json,time,tracemalloc
from u_tree_engine import evaluate as tree
from u_laurent_engine import compile_diagram,evaluate as sweep
from le_geometry import as_curve
from u_optimized_pipeline import curve_for
from k811_longitude_first_jet import basis
from benchmark_u_tree import KNOTS
from figure_eight_pipeline import immutable_export
from annihilation_checks import implementation_manifest

rows=[]
for knot,(p,b) in KNOTS.items():
    power=(p-1)//2
    spec,_=compile_diagram([as_curve(curve_for(p,b,'U'))]+basis(power),r3=200,beam=50)
    reference=None
    for method in ('sweep','window'):
        tracemalloc.start();start=time.monotonic()
        value,stats=sweep(spec) if method=='sweep' else tree(spec,method=method,max_pairs=2000000)
        elapsed=time.monotonic()-start;current,peak=tracemalloc.get_traced_memory();tracemalloc.stop()
        if reference is None:reference=value
        else:assert value==reference
        row={'knot':knot,'power':power,'method':method,'peak_python_bytes':peak,
             'profiled_seconds':elapsed,'exact_match':True,'peak_table_states':stats['peak_states']}
        rows.append(row);print(json.dumps(row),flush=True)
result={'schema':'U-tree-python-allocation-profile-v1','scope':'largest required U core power per knot; excludes native Sage allocations; fresh contractions',
        'measurements':rows,'implementation':implementation_manifest()}
print('RECEIPT',immutable_export('U_tree_python_memory',result),flush=True)
