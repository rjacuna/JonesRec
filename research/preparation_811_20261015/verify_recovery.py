"""Fail a packed checkpoint after its chunks, then resume a nontrivial graph."""
import gzip,json,sys,tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import prepare_shared as P
from skein_store import Store,digest
rows=json.loads(gzip.decompress((ROOT/'research/burden_expanded_52_20261015/final.json.gz').read_bytes()))['records']
row=max(rows,key=lambda r:len(r['selected_spec']['order']));spec=row['selected_spec']
class InterruptedStore(Store):
    enabled=True
    def put(self,task,kind,slot,value):
        if self.enabled and kind=='packed_commit' and slot==4:raise OSError('simulated failure after chunk publication')
        return super().put(task,kind,slot,value)
with tempfile.TemporaryDirectory() as folder:
    broken=InterruptedStore(Path(folder)/'interrupted.sqlite')
    try:P.evaluate(spec,broken,initial_slots=1,initial_updates=1,checkpoint_interval=2)
    except OSError:pass
    else:raise AssertionError('fault not injected')
    broken.enabled=False
    a,ra=P.evaluate(spec,broken,checkpoint_interval=7)
    direct=Store(Path(folder)/'direct.sqlite');b,rb=P.evaluate(spec,direct,checkpoint_interval=10000)
    assert a==b and ra==rb and P.evaluate(spec,broken)==(a,ra)
    assert P.B.U.encode(a)==row['polynomial']
    result={'complete':True,'diagram':row['diagram'],'core_power':row['core_power'],
            'crossings':len(spec['order']),'failure_after_chunks_before_commit':True,
            'resumed_from_last_committed_frontier':True,'different_checkpoint_cadence':True,
            'uninterrupted_result_and_trace_equal':True,'sources_sha256':digest(P.source_identity())}
with (Path(__file__).resolve().parent/'recovery_verification.json').open('x') as out:json.dump(result,out,indent=2)
print(json.dumps(result))
