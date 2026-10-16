"""Bounded throughput experiment on five distinct frozen knot families."""
import argparse,concurrent.futures,json,os,signal,subprocess,sys,threading,time
from pathlib import Path
root=Path(__file__).resolve().parents[2]
parser=argparse.ArgumentParser();parser.add_argument('--concurrent-knots',type=int,required=True);parser.add_argument('--workers',type=int,default=2)
a=parser.parse_args()
if not 1<=a.concurrent_knots<=5 or a.workers<1 or a.concurrent_knots*(a.workers+1)>16:raise ValueError('physical-core budget exceeded')
output=Path('/results');processes=set();lock=threading.RLock();stopping=False

def stop(*_):
 global stopping
 stopping=True
 with lock:
  for p in processes:
   if p.poll() is None:os.killpg(p.pid,signal.SIGTERM)
 raise SystemExit(143)
signal.signal(signal.SIGTERM,stop)

def run(knot):
 folder=output/'cohort'/knot;folder.mkdir(parents=True,exist_ok=True)
 cmd=[sys.executable,str(root/'deployment/aws_sage/run_frozen_benchmark.py'),'--inputs',str(root/'inputs/frozen_inputs.json.gz'),'--directory',str(folder),'--only',knot,'--workers',str(a.workers)]
 with (folder/'run.log').open('wb') as log:
  with lock:
   if stopping:raise RuntimeError('cohort stopped')
   p=subprocess.Popen(cmd,stdout=log,stderr=subprocess.STDOUT,start_new_session=True);processes.add(p)
  try:
   if p.wait()!=0:raise RuntimeError('knot failed: '+knot)
  finally:
   with lock:processes.discard(p)
 result=json.loads((folder/knot/'result.json').read_text())
 target=output/'computation'/knot;target.mkdir(parents=True,exist_ok=True)
 with (target/'result.json').open('x') as f:json.dump(result,f)
 return result
start=time.perf_counter()
try:
 with concurrent.futures.ThreadPoolExecutor(a.concurrent_knots) as pool:
  results=list(pool.map(run,['6_1','5_2','5_1','4_1','3_1']))
finally:
 with lock:
  for p in processes:
   if p.poll() is None:os.killpg(p.pid,signal.SIGTERM)
  for p in processes:
   try:p.wait(timeout=5)
   except subprocess.TimeoutExpired:os.killpg(p.pid,signal.SIGKILL);p.wait()
summary={'concurrent_knots':a.concurrent_knots,'workers_per_knot':a.workers,'wall_seconds':time.perf_counter()-start,'results':results}
with (output/'cohort_summary.json').open('x') as f:json.dump(summary,f,indent=2);f.flush();os.fsync(f.fileno())
print(json.dumps({k:v for k,v in summary.items() if k!='results'}),flush=True)
