"""Reuse the proved U-right prefix, then evaluate and fuse V-right."""
import os,sys,time,json,shutil,hashlib,traceback
from pathlib import Path
ROOT=Path('/work');BASE=Path('/data/attempt2/run/resident-v-right')
sys.path[:0]=[str(BASE/'code'),str(ROOT/'twobridge/symbolic_fusion_runtime'),str(ROOT/'twobridge')]
import checkpoints as C
from resident import Resident

def main():
 start=time.monotonic();resident=None
 deadline=json.loads(Path('/data/attempt2/run/computation_start.json').read_text())['deadline']
 def report(**data):
  data.update(unix=time.time(),elapsed=time.monotonic()-start,deadline=deadline)
  C.atomic(BASE/'status.json',C.canonical(data));print(json.dumps(data),flush=True)
 try:
  if time.time()>=deadline:raise RuntimeError('budget exhausted')
  designs=json.loads(Path('/data/attempt2/run/design.json').read_text())['designs'];sequences={};blocks={}
  for side in ('U','V'):
   seq=designs[side]['diagram']['instructions'];cut=next(i for i,e in enumerate(seq) if e[0]=='block_loop')
   sequences[side]=list(reversed(seq[cut+1:]));blocks[side]=seq[cut][1:]
  if sequences['V'][:len(sequences['U'])]!=sequences['U'] or len(sequences['V'])!=len(sequences['U'])+1:raise ValueError('right prefix witness failed')
  oldroot=Path('/data/attempt2/run/resident-right/resident');target=BASE/'resident'
  if target.exists():raise ValueError('fresh migration required')
  shutil.copytree(oldroot,target,copy_function=os.link,ignore=shutil.ignore_patterns('*.lock','shuffle'))
  oldpin=json.loads((oldroot/'actors/0/checkpoints/identity.json').read_text());pin=json.loads(json.dumps(oldpin))
  added=[Path(__file__),BASE/'code/resident.py']
  for path in added:pin['sources'][str(path)]=C.digest_file(path)
  identity=hashlib.sha256(C.canonical(pin)).hexdigest();rewritten={}
  report(stage='migrating_completed_U_right',prefix_events=len(sequences['U']))
  for rank in range(32):
   directory=target/'actors'/str(rank);store=C.Store(directory/'checkpoints',oldpin,lock=False)
   try:
    for path in store.path.glob('*.head.json'):
     head=json.loads(path.read_text());store._verify(head);head['identity']=identity;head.pop('manifest_sha256')
     head['manifest_sha256']=hashlib.sha256(C.canonical(head)).hexdigest();C.atomic(path,C.canonical(head));rewritten[str(path.relative_to(target))]=head['manifest_sha256']
    C.atomic(store.path/'identity.json',C.canonical(pin))
   finally:store.close()
   for path in added:C.atomic(directory/'source'/(pin['sources'][str(path)]+'-'+path.name),path.read_bytes())
   C.atomic(directory/'source/manifest.json',C.canonical(pin))
  for path in target.glob('*.manifest.json'):
   body=json.loads(path.read_text());sha=body.pop('sha256')
   if hashlib.sha256(C.canonical(body)).hexdigest()!=sha:raise ValueError('source global manifest hash')
   for row in body['shards']:row['sha256']=rewritten[row['head']]
   body['parent_manifest_sha256']=sha;body['sha256']=hashlib.sha256(C.canonical(body)).hexdigest();C.atomic(path,C.canonical(body))
  C.atomic(target/'configuration.json',C.canonical({'workers':32,'pin_sha256':identity}))
  C.atomic(BASE/'migration.json',C.canonical({'old_identity':hashlib.sha256(C.canonical(oldpin)).hexdigest(),'new_identity':identity,'only_added_source_files':[str(p) for p in added],'exact_event_prefix_verified':True,'prefix_events':64,'reverse':True,'initial_boundary':['a','a'],'source_U_right_complete':True}))
  resident=Resident(target,pin,32,reserve=2*2**30)
  rows=resident.restore('U-right')
  if resident.phases['U-right']['index']!=64:raise ValueError('U-right not complete')
  resident.all(op='clone',key='V-right',source='U-right');resident.phases['V-right']={'index':64}
  resident.checkpoint('V-right',False);report(stage='V_right_prefix_saved',checkpoint=64,total=65)
  resident.contract('V-right',sequences['V'],True,{})
  report(stage='contraction_complete',checkpoint=65,total=65)
  resident.fuse('V-right',*blocks['V']);report(stage='fusion_complete')
 except BaseException as error:report(stage='failed',error=repr(error),traceback=traceback.format_exc())
 finally:
  if resident:resident.close()
  if resident and not any(p.is_alive() for p in resident.processes):shutil.rmtree(BASE/'resident/shuffle',ignore_errors=True)
if __name__=='__main__':main()
