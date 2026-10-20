"""Verified, immutable checkpoint transfer for the adaptive-admission revision."""
import sys,json,hashlib,os,shutil
from pathlib import Path
CODE=Path(__file__).resolve().parents[1];sys.path.insert(0,str(CODE))
import checkpoints as C
from resources import source_pin
from run import freeze_sources

def handoff(source,target):
 source,target=Path(source),Path(target);target.mkdir(exist_ok=True)
 old=json.loads((source/'checkpoints/identity.json').read_text())
 C.atomic(target/'design.json',(source/'design.json').read_bytes())
 new=source_pin(CODE/'run.py',[CODE,CODE.parents[1]/'twobridge'],[target/'design.json'])
 oldfiles={};newfiles={}
 for name,sha in old['sources'].items():
  archived=source/'source'/(sha+'-'+Path(name).name)
  if hashlib.sha256(archived.read_bytes()).hexdigest()!=sha:raise ValueError('old source archive mismatch')
  key=('local',Path(name).name) if '/symbolic_fusion_adaptive_20261017/' in name else ('dependency',name)
  oldfiles[key]=sha
 for name,sha in new['sources'].items():
  key=('local',Path(name).name) if str(CODE)+'/' in name else ('dependency',name)
  newfiles[key]=sha
 changed={key for key in oldfiles.keys()|newfiles.keys() if oldfiles.get(key)!=newfiles.get(key)}
 allowed={('local',name) for name in ('run.py','weight_batches.py','test_weight_batches.py')}
 if not changed<=allowed:raise ValueError('unexpected source changes: '+str(changed-allowed))
 if old['runtime']!=new['runtime']:raise ValueError('runtime changed')
 freeze_sources(new,target/'source')
 a=C.Store(source/'checkpoints',old);b=C.Store(target/'checkpoints',new)
 try:
  phases=[]
  for path in sorted((source/'checkpoints').glob('*.head.json')):
   head=json.loads(path.read_text());a._verify(head)
   for chunk in head['chunks']:
    src=source/'checkpoints'/chunk['file'];dst=target/'checkpoints'/chunk['file']
    if not dst.exists():
     try:os.link(src,dst)
     except OSError:shutil.copy2(src,dst)
   head['identity']=b.identity;head['meta']['migration_source_identity']=a.identity
   head.pop('manifest_sha256',None);head['manifest_sha256']=hashlib.sha256(C.canonical(head)).hexdigest();b._verify(head)
   C.atomic(b._head(path.name[:-10]),C.canonical(head));phases.append({'phase':path.name[:-10],'index':head['meta'].get('index'),'complete':head['meta'].get('complete')})
  if (source/'results').exists():
   results=target/'results';results.mkdir(exist_ok=True)
   old_results=C.Results(source/'results',a.identity);new_results=C.Results(results,b.identity)
   for path in sorted((source/'results').glob('*.receipt.json')):
    name=path.name[:-13]
    if name=='result.json':continue
    new_results.save(name,old_results.load(name))
  C.atomic(target/'migration.json' ,C.canonical({'source':str(source),'source_identity':a.identity,'target_identity':b.identity,'changed_control_files':sorted(changed),'phases':phases,'original_retained':True}))
 finally:a.close();b.close()
 print('MIGRATED '+str(target),flush=True)

if __name__=='__main__':handoff(sys.argv[1],sys.argv[2])
