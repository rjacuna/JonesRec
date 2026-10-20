"""One-event, direct-to-worker restoration trial; never gathers a frontier."""
import os,sys,json,time,threading,traceback,shutil,signal
from pathlib import Path
ROOT=Path('/work');BASE=Path('/data/attempt2/run/resident-trial')
sys.path[:0]=[str(BASE/'code'),str(ROOT/'twobridge/symbolic_fusion_runtime'),str(ROOT/'twobridge')]
import checkpoints as C
import run as R
from resident import Resident
from resources import memory_snapshot

def main():
 deadline=json.loads(Path('/data/attempt2/run/computation_start.json').read_text())['deadline']
 if time.time()>=deadline-60:raise RuntimeError('insufficient time before original deadline')
 start=time.monotonic();r=None;done=threading.Event();peak=0
 def report(**data):
  data.update(elapsed=time.monotonic()-start,unix=time.time())
  C.atomic(BASE/'status.json',C.canonical(data));print(json.dumps(data),flush=True)
 def guard():
  nonlocal peak
  while not done.wait(1):
   m=memory_snapshot();peak=max(peak,m.get('cgroup_current_bytes',0))
   if time.time()>=deadline-5 or m['available_bytes']<24*2**30:
    C.atomic(BASE/'guard_stop.json',C.canonical({'deadline':deadline,'unix':time.time(),'memory':m}))
    if r:
     for p in r.processes:
      if p.is_alive():p.kill()
    return
 thread=threading.Thread(target=guard,daemon=True);thread.start()
 try:
  source=BASE/'source-input';source.mkdir(exist_ok=True)
  original=Path('/data/run/checkpoints');head=json.loads((original/'U-left.head.json').read_text())
  if head['meta']['index']!=324:raise ValueError('expected original immutable checkpoint324')
  for name in ['identity.json','U-left.head.json']+[x['file'] for x in head['chunks']]:
   target=source/name
   if not target.exists():os.link(original/name,target)
  design=Path('/data/attempt2/run/design.json');spec=json.loads(design.read_text())
  events=spec['designs']['U']['diagram']['instructions'];cut=next(i for i,e in enumerate(events) if e[0]=='block_loop')
  pin={'sources':{},'inputs':{str(design):C.digest_file(design)},'experiment':'worker-resident-direct-import-v1'}
  for folder in (ROOT/'twobridge/symbolic_fusion_runtime',BASE/'code'):
   for path in folder.glob('*.py'):pin['sources'][str(path)]=C.digest_file(path)
  for path in (ROOT/'twobridge').glob('*.py'):pin['sources'][str(path)]=C.digest_file(path)
  report(stage='starting',checkpoint=324,total=cut,deadline=deadline,next_event=events[324],workers=32)
  r=Resident(BASE/'resident',pin,32,reserve=24*2**30)
  t=time.monotonic();rows=r.import_external('U-left',source)
  report(stage='restored',checkpoint=324,total=cut,restore_seconds=time.monotonic()-t,states=sum(x['states'] for x in rows))
  for rank in range(32):R.freeze_sources(pin,BASE/'resident'/'actors'/str(rank)/'source')
  t=time.monotonic()
  r.contract('U-left',events[:325],False,{})
  report(stage='event_committed',checkpoint=325,total=cut,event_and_checkpoint_seconds=time.monotonic()-t,
    peak_cgroup_bytes=peak,peer_bytes=r.peer_bytes,exact_comparison_pending=True,bulk_frontier_bytes_through_coordinator=0)
 except BaseException as e:
  report(stage='stopped' if (BASE/'guard_stop.json').exists() else 'failed',error=repr(e),traceback=traceback.format_exc(),peak_cgroup_bytes=peak)
 finally:
  done.set()
  if r:r.close()
  thread.join(timeout=2)
  # Shuffle is recomputable; remove only after every actor has exited.
  if r and not any(p.is_alive() for p in r.processes):shutil.rmtree(BASE/'resident'/'shuffle',ignore_errors=True)

if __name__=='__main__':main()
