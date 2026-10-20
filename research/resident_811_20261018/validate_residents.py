"""Hash every committed shard and decode exact samples from restored stores."""
import sys,json,hashlib
from pathlib import Path
sys.path[:0]=['/work/twobridge/symbolic_fusion_runtime','/work/twobridge']
import checkpoints as C

def check_store(root):
 pin=json.loads((root/'checkpoints/identity.json').read_text())
 for name,sha in pin['sources'].items():
  if C.digest_file(root/'source'/(sha+'-'+Path(name).name))!=sha:raise ValueError('source hash '+str(root))
 store=C.Store(root/'checkpoints',pin,lock=False);heads={}
 try:
  for path in store.path.glob('*.head.json'):
   head=json.loads(path.read_text());store._verify(head);count=0
   for state,value in store.iter_rows(head):
    count+=1
    if count>=4:break
   heads[path.name]={'sha256':head['manifest_sha256'],'index':head['meta']['index'],'sample_rows':count,'rows':head['rows']}
 finally:store.close()
 return heads

def main():
 root=Path(sys.argv[1]);result={}
 for name in ('resident-only','resident-right','resident-v-right','resident-trial'):
  directory=root/name/'resident';manifests=list(directory.glob('*.manifest.json'))
  if not manifests:continue
  stores={rank:check_store(directory/'actors'/str(rank)) for rank in range(32)}
  phases={}
  for path in manifests:
   body=json.loads(path.read_text());sha=body.pop('sha256')
   if hashlib.sha256(C.canonical(body)).hexdigest()!=sha:raise ValueError('global manifest hash')
   if body['workers']!=32 or sorted(r['rank'] for r in body['shards'])!=list(range(32)):raise ValueError('global shard inventory')
   for row in body['shards']:
    relative=Path(row['head'])
    if relative!=Path('actors')/str(row['rank'])/'checkpoints'/relative.name:raise ValueError('shard path')
    head=stores[row['rank']][relative.name]
    if head['sha256']!=row['sha256'] or head['index']!=body['index']:raise ValueError('shard barrier mismatch')
   phases[path.name]={'index':body['index'],'complete':body['complete'],'workers':32,'sha256':sha}
  result[name]={'phases':phases,'source_and_payload_hashes_verified':True,'exact_samples_decoded':True}
 uv=root/'resident-only/uv'
 if (uv/'checkpoints/identity.json').exists():result['resident-only-uv']=check_store(uv)
 for name in ('U-left','U-right'):
  imp=root/'resident-only/imports'/name
  if (imp/'checkpoints/identity.json').exists():result['import-'+name]=check_store(imp)
 print(json.dumps(result),flush=True)
if __name__=='__main__':main()
