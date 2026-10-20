"""User-authorized resident-only continuation within the original deadline."""
import sys,os,time,json,threading,shutil,traceback
from pathlib import Path
ROOT=Path('/work');BASE=Path('/data/attempt2/run/resident-only');CODE=BASE/'code'
sys.path[:0]=[str(CODE),str(ROOT/'twobridge/symbolic_fusion_runtime'),str(ROOT/'twobridge'),str(ROOT)]
import checkpoints as C
import run as R
from resident import Resident
from resources import memory_snapshot
from cloud.job import certify

def main():
 deadline=json.loads(Path('/data/attempt2/run/computation_start.json').read_text())['deadline']
 if time.time()>=deadline:raise RuntimeError('original budget exhausted')
 target=BASE/'uv';target.mkdir(exist_ok=True)
 for name in ('design.json','inputs.json'):C.atomic(target/name,(Path('/data/attempt2/run')/name).read_bytes())
 snapshots={}
 for key,parent in [('U-left',Path('/data/attempt2/run')),('U-right',Path('/data/attempt2/run/right-helper'))]:
  source=parent/'checkpoints';head=json.loads((source/(key+'.head.json')).read_text());dest=BASE/'imports'/key
  (dest/'checkpoints').mkdir(parents=True,exist_ok=True);(dest/'source').mkdir(exist_ok=True)
  for name in ['identity.json',key+'.head.json']+[r['file'] for r in head['chunks']]:
   dst=dest/'checkpoints'/name
   if not dst.exists():os.link(source/name,dst)
  for path in (parent/'source').iterdir():
   if path.is_file() and not (dest/'source'/path.name).exists():os.link(path,dest/'source'/path.name)
  pin=json.loads((source/'identity.json').read_text())
  if set(pin['inputs'].values())!={C.digest_file(target/'design.json')}:raise ValueError('import design mismatch')
  snapshots[key]=dest/'checkpoints'
 resident=None;finished=threading.Event();peak=0;started=time.monotonic()
 def report(**data):
  data.update(unix=time.time(),elapsed=time.monotonic()-started,deadline=deadline,peak_shared_bytes=peak)
  C.atomic(BASE/'status.json',C.canonical(data));print(json.dumps(data),flush=True)
 def guard():
  nonlocal peak
  cg=Path('/sys/fs/cgroup')
  while not finished.wait(1):
   mem=int((cg/'memory.current').read_text());swap=int((cg/'memory.swap.current').read_text());peak=max(peak,mem)
   reason='deadline' if time.time()>=deadline-3 else 'storage' if shutil.disk_usage(BASE).free<12*2**30 else 'memory_and_swap' if mem+swap>381*2**30 else None
   if reason:
    C.atomic(BASE/'guard_stop.json',C.canonical({'reason':reason,'memory':mem,'swap':swap,'unix':time.time()}))
    if resident:
     for p in resident.processes:
      if p.is_alive():p.kill()
    return
 old_pin=R.source_pin
 def source_pin(*args,**kwargs):
  pin=old_pin(*args,**kwargs)
  for path in [Path(__file__),CODE/'resident.py']:pin['sources'][str(path)]=C.digest_file(path)
  return pin
 R.source_pin=source_pin;real_compute=R.compute
 def compute(side,design):
  nonlocal resident
  if side not in ('U','V'):return real_compute(side,design)
  if resident is None:
   resident=Resident(BASE/'resident',R.STORE.pin,32,reserve=1*2**30)
   for rank in range(32):R.freeze_sources(R.STORE.pin,BASE/'resident'/'actors'/str(rank)/'source')
   original=resident.contract
   def contract(key,events,reverse,reuse):
    if key in snapshots and key not in resident.phases and not (resident.root/(key+'.manifest.json')).exists():
     begin=time.monotonic();rows=resident.import_external(key,snapshots[key])
     report(stage='restored',phase=key,checkpoint=rows[0]['index'],states=sum(x['states'] for x in rows),restore_seconds=time.monotonic()-begin)
    return original(key,events,reverse,reuse)
   resident.contract=contract
  report(stage='evaluating',side=side)
  weights=resident.evaluate(side,design,R.REUSE_PLAN)
  R.STORE.save(side+'-weights',{'weights':weights,'index':1,'complete':True})
  return real_compute(side,design)
 R.compute=compute
 thread=threading.Thread(target=guard,daemon=True);thread.start()
 try:
  report(stage='starting',workers=32)
  R.execute(target/'design.json',target,workers=32,threshold=128,interval=480,reserve=1*2**30,
      half_first=True,task_cache=False,transport='native',parallel_stage='all',reuse_prefixes=True)
  report(stage='U_V_complete');certify(target,32);report(stage='annihilation_certified')
 except BaseException as error:
  report(stage='stopped' if (BASE/'guard_stop.json').exists() else 'failed',error=repr(error),traceback=traceback.format_exc())
 finally:
  finished.set()
  if resident:resident.close()
  thread.join(timeout=2)
  if resident and not any(p.is_alive() for p in resident.processes):shutil.rmtree(BASE/'resident'/'shuffle',ignore_errors=True)

if __name__=='__main__':main()
