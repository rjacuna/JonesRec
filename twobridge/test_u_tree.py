"""Exact arbitrary-region gluing, checkpoint/guard replay and chunk integrity."""
import tempfile
from pathlib import Path
from copy import deepcopy
from sage.all import ZZ
from u_tree_engine import evaluate,glue,polynomial_product
from u_laurent_engine import compile_diagram,evaluate as sweep
from le_geometry import peripheral,as_curve
from skein_store import Store,digest

assert glue(((0,1,1,0),),[(0,1,(1,0))]) == ((),[(0,0)])
assert glue(((0,1,1,0),),[(0,1,(0,0))]) == ((),[(1,0)])
spec,_=compile_diagram([as_curve(peripheral(3,1,0)[0])],r3=200,beam=50)
reference,_=sweep(spec)
for method in ('window12','window','sweep','block4','block8','greedy','balanced','product','state','statecost'):
    value,stats=evaluate(spec,method=method)
    assert value==reference,method
with tempfile.TemporaryDirectory() as directory:
    store=Store(Path(directory)/'tree.sqlite');task=digest({'test':'tree-resume'})
    try:evaluate(spec,store,task,method='block4',max_states=1,chunk_size=1)
    except RuntimeError:pass
    else:raise AssertionError('guard did not fire')
    assert store.slots(task,'tree_node')
    value,stats=evaluate(spec,store,task,method='block4',chunk_size=1)
    assert value==reference and stats['nodes_reused']>0
    with store.connect() as db:count=db.execute('SELECT count(*) FROM skein_bindings').fetchone()[0]
    again,stats=evaluate(spec,store,task,method='block4',chunk_size=1)
    with store.connect() as db:assert count==db.execute('SELECT count(*) FROM skein_bindings').fetchone()[0]
    assert again==reference
    altered=deepcopy(spec);altered['factor']=[[0,0,0,0,2]]
    try:evaluate(altered,store,task,method='block4')
    except ValueError:pass
    else:raise AssertionError('different input reused same task')
# Force the exact compiled polynomial product branch, including negative powers.
a={(i-20,i%3,0,0):(-1)**i*(i+1) for i in range(40)}
b={(i-10,0,i%2,0):i+3 for i in range(40)}
from u_laurent_engine import multiply
assert polynomial_product(a,b)==multiply(a,b)
print('PASS all planners, signed gluing, chunked guard/resume/idempotence, input binding and fast exact product')
