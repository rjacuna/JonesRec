"""Independently compute the missing uncolored second peripheral slope.

Use the existing exact integer-polynomial engine, including certified
Reidemeister simplification before its relative frontier contraction.
This kernel is shared by the on-demand fusion reduction of fixed P12.
"""
import hashlib,time
from pathlib import Path
from le_geometry import peripheral,as_curve
from exact_relative_frontier import compile_exact,contract_exact
from six_three_trace_inputs import RUN
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB
from figure_eight_pipeline import immutable_export


def run(max_terms=500000000,max_memory_gib=4):
    started=time.time();store=Store(DEFAULT_DB)
    design={'schema':'six-three-independent-exact-V0-v1','presentation':[13,5],
            'sources':{name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
                       for name in ('six_three_exact_V0.py','exact_relative_frontier.py','le_geometry.py','graph_bracket.py')}}
    task=digest(design);store.put(task,'input',0,design)
    ref=store.get(RUN,'reconstruction','V:0')
    if ref is None:
        spec=compile_exact([as_curve(peripheral(13,5,1)[0])],store)
        raw,key,reused=contract_exact(spec,store,max_terms=max_terms,max_memory_gib=max_memory_gib)
        ref={'task':key};store.put(RUN,'reconstruction','V:0',ref)
    else:raw=store.get(ref['task'],'result',0)
    result={'task':task,'design':design,'reference':ref,'raw_sha256':digest(raw),
            'terms':len(raw),'elapsed_seconds':time.time()-started,'annihilation_proved':False}
    store.put(task,'result',0,result);print('SAVED',immutable_export('six_three_exact_V0',result),flush=True)
    return result

if __name__=='__main__':run()
