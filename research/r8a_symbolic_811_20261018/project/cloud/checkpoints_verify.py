"""Verify saved source, checkpoint payload hashes and sample exact decoding."""
import sys,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/'twobridge/symbolic_fusion_runtime'),str(ROOT/'twobridge')]
import checkpoints as C

def main():
 root=Path(sys.argv[1]);pin=json.loads((root/'checkpoints/identity.json').read_text())
 for name,sha in pin['sources'].items():
  archived=root/'source'/(sha+'-'+Path(name).name)
  if C.digest_file(archived)!=sha:raise ValueError('source archive mismatch')
 store=C.Store(root/'checkpoints',pin);phases=[]
 try:
  for path in sorted((root/'checkpoints').glob('*.head.json')):
   head=json.loads(path.read_text());store._verify(head)
   decoded=0
   for state,value in store.iter_rows(head):
    decoded+=1
    if decoded>=4:break
   phases.append({'phase':path.name[:-10],'index':head['meta'].get('index'),'complete':head['meta'].get('complete'),'states':head['rows'],'sample_rows_decoded':decoded})
 finally:store.close()
 print(json.dumps({'source_snapshots_verified':True,'all_checkpoint_payload_hashes_verified':True,'phases':phases}),flush=True)
if __name__=='__main__':main()
