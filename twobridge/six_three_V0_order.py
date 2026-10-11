"""Keep the V0 diagram fixed and optimize only its contraction order.

All started native and fusion frontiers remain immutable. Validate literal
edge equality and the complete vertex permutation before contracting.
"""
import hashlib,time
from pathlib import Path
import graph_bracket as G
from connected_frontier_order import order
from exact_relative_frontier import compile_exact,contract_exact
from le_geometry import peripheral,as_curve
from six_three_trace_inputs import RUN
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB
from figure_eight_pipeline import immutable_export


def run():
    store=Store(DEFAULT_DB);started=time.time()
    spec=compile_exact([as_curve(peripheral(13,5,1)[0])],store)
    design={'schema':'six-three-V0-connected-order-v1','original_task':digest(spec),
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'beam_width':200,'order_source_sha256':hashlib.sha256(Path(__file__).with_name('connected_frontier_order.py').read_bytes()).hexdigest()}
    task=digest(design);store.put(task,'input',0,design)
    old=store.get(task,'result',0)
    if old is not None:return old
    candidate=store.get(task,'candidate',0)
    if candidate is None:
        candidate=dict(spec,order=order(G.decode(tuple(tuple(row) for row in spec['edges'])),beam_width=200))
        if sorted(candidate['order'])!=sorted(spec['order']):raise ValueError('invalid vertex permutation')
        if {k:v for k,v in candidate.items() if k!='order'}!={k:v for k,v in spec.items() if k!='order'}:raise ValueError('diagram changed')
        store.put(task,'candidate',0,candidate)
    if digest(candidate)==digest(spec):
        result={'task':task,'design':design,'ordering_improved':False,'native_task':digest(spec),'elapsed_seconds':time.time()-started}
        store.put(task,'result',0,result)
        print('SAME ORDER: reuse existing native contraction',digest(spec),flush=True)
        return result
    print('CONNECTED V0 TASK',task,'native',digest(candidate),flush=True)
    raw,key,reused=contract_exact(candidate,store,max_terms=500000000,max_memory_gib=4)
    existing=store.get(RUN,'reconstruction','V:0')
    if existing is None:store.put(RUN,'reconstruction','V:0',{'task':key})
    elif store.get(existing['task'],'result',0)!=raw:raise ValueError('independent V0 ordering disagrees')
    result={'task':task,'design':design,'native_task':key,'terms':len(raw),'raw_sha256':digest(raw),'elapsed_seconds':time.time()-started}
    store.put(task,'result',0,result);print('SAVED',immutable_export('six_three_V0_order',result),flush=True)
    return result

if __name__=='__main__':run()
