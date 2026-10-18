"""Bounded throughput experiment on five distinct frozen knot families."""
import argparse,concurrent.futures,json,os,signal,subprocess,sys,threading,time
from pathlib import Path
root=Path(__file__).resolve().parents[2]
parser=argparse.ArgumentParser();parser.add_argument('--concurrent-knots',type=int,required=True);parser.add_argument('--workers',type=int,default=2)
a=parser.parse_args()
if not 1<=a.concurrent_knots<=5 or a.workers<1 or a.concurrent_knots*(a.workers+1)>16:raise ValueError('physical-core budget exceeded')
output=Path('/results');processes=set();lock=threading.RLock();stopping=False

def publish(path,data):
 if path.exists():
  if path.read_bytes()!=data:raise ValueError('conflicting immutable cohort artifact: '+str(path))
  return
 temporary=path.with_suffix(path.suffix+'.tmp')
 with temporary.open('wb') as f:f.write(data);f.flush();os.fsync(f.fileno())
 temporary.replace(path)
 descriptor=os.open(path.parent,os.O_RDONLY)
 try:os.fsync(descriptor)
 finally:os.close(descriptor)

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
 publish(target/'result.json',(folder/knot/'result.json').read_bytes())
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
summary_path=output/'cohort_summary.json'
if summary_path.exists():
 previous=json.loads(summary_path.read_text())
 if previous['results']!=results:raise ValueError('conflicting recovered cohort results')
 summary=previous
else:publish(summary_path,(json.dumps(summary,indent=2)+'\n').encode())
print(json.dumps({k:v for k,v in summary.items() if k!='results'}),flush=True)
