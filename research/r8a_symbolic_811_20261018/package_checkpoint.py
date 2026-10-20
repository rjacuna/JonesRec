"""Package only the committed symbolic checkpoint and its exact source snapshot."""
import hashlib,json,tarfile,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
LOCAL=ROOT/'research/symbolic_fusion_811_20261018'
OUT=Path(__file__).resolve().parent

def sha(path):
 with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def main():
 checkpoints=LOCAL/'fusion/checkpoints';identity=json.loads((checkpoints/'identity.json').read_text())
 files={};phases=[]
 for path in sorted(checkpoints.glob('*.head.json')):
  head=json.loads(path.read_text());unsigned={k:v for k,v in head.items() if k!='manifest_sha256'}
  canonical=json.dumps(unsigned,sort_keys=True,separators=(',',':')).encode()
  if hashlib.sha256(canonical).hexdigest()!=head['manifest_sha256']:raise ValueError('manifest mismatch')
  if hashlib.sha256(json.dumps(identity,sort_keys=True,separators=(',',':')).encode()).hexdigest()!=head['identity']:
   raise ValueError('identity mismatch')
  files['checkpoint/'+path.name]=path
  for chunk in head['chunks']:
   path=checkpoints/chunk['file']
   if sha(path)!=chunk['sha256']:raise ValueError('payload mismatch')
   files['checkpoint/'+path.name]=path
  phases.append({'phase':path.name,'index':head['meta']['index'],'states':head['rows'],'complete':head['meta']['complete']})
 files['checkpoint/identity.json']=checkpoints/'identity.json'
 for path in (LOCAL/'fusion/source').iterdir():
  if path.is_file():files['source/'+path.name]=path
 for name in ('design.json','inputs.json','certify.py'):
  files[name]=LOCAL/name
 target=OUT/'checkpoint.tar'
 if target.exists():raise ValueError('immutable package already exists')
 with tarfile.open(target,'w') as tar:
  for arc,path in sorted(files.items()):tar.add(path,arcname=arc,recursive=False)
 receipt={'checkpoint_index':324,'states':211200,'files':len(files),'bytes':target.stat().st_size,
          'sha256':sha(target),'source_identity':head['identity'],'runtime':identity['runtime'],
          'AWS_started':False,'transfer_path':str(target),'created_unix':time.time()}
 (OUT/'checkpoint_package.json').write_text(json.dumps(receipt,indent=2));print(json.dumps(receipt),flush=True)
if __name__=='__main__':main()
