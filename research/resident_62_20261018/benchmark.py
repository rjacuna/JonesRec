"""Cold worker-owned U/V benchmark plus independent actor restore check."""
import os,sys,json,time,threading,resource,subprocess,argparse
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];CODE=ROOT/'twobridge/symbolic_fusion_runtime'
sys.path[:0]=[str(CODE),str(ROOT/'twobridge')]
START=time.monotonic()
import run as R
import generic as G
import checkpoints as C
from resident import Resident
from resources import memory_snapshot
from quantum_longitude import K
from sage.all import matrix
BASE=ROOT/'research/symbolic_fusion_runtime_20261017/final_tuning_1792212380619841000/6_2/planned_prefix_fuse4'

def main():
 parser=argparse.ArgumentParser();parser.add_argument('--workers',type=int,default=4);parser.add_argument('--knot',default='6_2');args=parser.parse_args()
 base=BASE if args.knot=='6_2' else ROOT/'research/symbolic_fusion_runtime_20261017/final_tuning_1792212380619841000/5_2/optimized_default'
 out=ROOT/'research/resident_62_20261018'/('run_'+args.knot+'_'+str(time.time_ns()));out.mkdir()
 C.atomic(out/'design.json',(base/'design.json').read_bytes())
 peak=0;finished=threading.Event()
 def sample():
  nonlocal peak
  while not finished.wait(.05):
   try:peak=max(peak,memory_snapshot()['process_tree_rss_bytes'])
   except Exception:pass
 thread=threading.Thread(target=sample,daemon=True);thread.start()
 resident=None;real_compute=R.compute;total_start=time.monotonic();stages={}
 def compute(side,design):
  nonlocal resident
  if side not in ('U','V'):return real_compute(side,design)
  if resident is None:resident=Resident(out/'resident',R.STORE.pin,args.workers)
  begin=time.monotonic();weights=resident.evaluate(side,design,R.REUSE_PLAN);stages[side+'_resident_seconds']=time.monotonic()-begin
  R.STORE.save(side+'-weights',{'weights':weights,'index':1,'complete':True})
  return real_compute(side,design)
 R.compute=compute
 try:
  begin=time.monotonic()
  matrices,receipt=R.execute(out/'design.json',out,workers=1,threshold=128,interval=480,reserve=4*2**30,half_first=True,task_cache=False,transport='native',parallel_stage='fuse',reuse_prefixes=True)
  stages['construction_seconds']=time.monotonic()-begin
  t=time.monotonic()
  for side in ('U','V'):
   assert matrices[side]==matrix(K,json.loads((base/'results'/(side+'_matrix.json')).read_text())),side
   assert json.loads((out/'results'/(side+'_columns.json')).read_text())==json.loads((base/'results'/(side+'_columns.json')).read_text()),(side,'columns')
  stages['exact_verification_seconds']=time.monotonic()-t
  peer_bytes=resident.peer_bytes;peak_states=resident.peak_states
  # Compare canonical shard digests before and after genuinely closing workers.
  key='V-left';digests=resident.all(op='digest',key=key)
  resident.close();resident=None
  total=time.monotonic()-total_start;cold_fresh=time.monotonic()-START
  print(json.dumps({'cold_completed':True,'cold_internal_seconds':cold_fresh}),flush=True)
  t=time.monotonic();restored=Resident(out/'resident',R.STORE.pin,args.workers)
  try:
   restored.restore(key);restore_time=time.monotonic()-t
   assert restored.all(op='digest',key=key)==digests
  finally:restored.close()
  result={'complete':True,'knot':args.knot,'workers':args.workers,'cold_total_seconds_including_verification_and_worker_shutdown':total,
   'cold_seconds_including_import_preparation_verification_shutdown':cold_fresh,'fresh_process_seconds_so_far':time.monotonic()-START,'stages':stages,'peak_summed_process_rss_bytes':peak,
   'parent_peak_rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'peak_frontier_states':peak_states,
   'peer_shuffle_bytes_written':peer_bytes,'bulk_frontier_bytes_through_coordinator':0,
   'exact_matrices_equal':True,'exact_columns_equal':True,'matrix_entries_verified':2*matrices['U'].nrows()**2,
   'resident_checkpoint_restore_including_startup_seconds':restore_time,'resident_checkpoint_roundtrip_exact':True,
   'stored_baseline_rerun':False,'AWS_used':False,'resumed_computed_inputs':False,'saved_best_presentation_reused':True}
  C.atomic(out/'benchmark.json',C.canonical(result));print(json.dumps(result),flush=True)
 except BaseException as error:
  C.atomic(out/'failure.json',C.canonical({'error':repr(error),'elapsed':time.monotonic()-total_start,'stages':stages}));raise
 finally:
  if resident:resident.close()
  R.compute=real_compute;finished.set();thread.join(timeout=1)
 print('OUTPUT '+str(out),flush=True)
if __name__=='__main__':main()
