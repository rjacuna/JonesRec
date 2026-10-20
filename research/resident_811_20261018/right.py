"""Right-only resident contraction followed by fusion; original deadline."""
import sys,time,json,traceback,shutil
from pathlib import Path
ROOT=Path('/work');BASE=Path('/data/attempt2/run/resident-right')
sys.path[:0]=[str(BASE/'code'),str(ROOT/'twobridge/symbolic_fusion_runtime'),str(ROOT/'twobridge')]
import checkpoints as C
import run as R
from resident import Resident
def main():
 deadline=json.loads(Path('/data/attempt2/run/computation_start.json').read_text())['deadline']
 if time.time()>=deadline:raise RuntimeError('budget exhausted')
 source=Path('/data/attempt2/run/resident-only/imports/U-right/checkpoints')
 pin=json.loads((source/'identity.json').read_text());pin['sources']=dict(pin['sources'])
 for path in [Path(__file__),BASE/'code/resident.py']:pin['sources'][str(path)]=C.digest_file(path)
 # Source snapshot paths referenced by old pin are still present unchanged.
 design=json.loads(Path('/data/attempt2/run/design.json').read_text())['designs']['U']['diagram']['instructions']
 cut=next(i for i,e in enumerate(design) if e[0]=='block_loop');p,n=design[cut][1:];events=list(reversed(design[cut+1:]))
 resident=None;start=time.monotonic()
 def report(**data):
  data.update(unix=time.time(),elapsed=time.monotonic()-start,deadline=deadline)
  C.atomic(BASE/'status.json',C.canonical(data));print(json.dumps(data),flush=True)
 try:
  report(stage='restoring',checkpoint=56,total=len(events),workers=32)
  resident=Resident(BASE/'resident',pin,32,reserve=2*2**30)
  # Preserve archived source bytes, not current files with reused path names.
  archived=Path('/data/attempt2/run/resident-only/imports/U-right/source')
  for rank in range(32):
   dest=BASE/'resident/actors'/str(rank)/'source';dest.mkdir(exist_ok=True)
   for name,sha in pin['sources'].items():
    previous=archived/(sha+'-'+Path(name).name)
    data=previous.read_bytes() if previous.exists() else Path(name).read_bytes()
    import hashlib
    if hashlib.sha256(data).hexdigest()!=sha:raise ValueError('source archive mismatch')
    C.atomic(dest/(sha+'-'+Path(name).name),data)
   C.atomic(dest/'manifest.json',C.canonical(pin))
  rows=resident.import_external('U-right',source)
  report(stage='contracting',checkpoint=rows[0]['index'],total=len(events),restore_seconds=time.monotonic()-start)
  resident.contract('U-right',events,True,{})
  report(stage='contraction_complete',checkpoint=len(events),total=len(events))
  resident.fuse('U-right',p,n);report(stage='fusion_complete')
 except BaseException as error:report(stage='stopped',error=repr(error),traceback=traceback.format_exc())
 finally:
  if resident:resident.close()
  if resident and not any(p.is_alive() for p in resident.processes):shutil.rmtree(BASE/'resident/shuffle',ignore_errors=True)
if __name__=='__main__':main()
