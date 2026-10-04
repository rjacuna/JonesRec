"""Correct proof-backend provenance without changing checked Lean sources/outputs."""
import pathlib,json,hashlib
R=pathlib.Path(__file__).resolve().parents[2];O=R/'out/qholo'
def pin(p):b=p.read_bytes();return dict(path=str(p.relative_to(R)),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))
def main():
 for c in range(7,12):
  m=O/f'skein_811_terminal_oldflux{c:02d}_split_manifest.json';p=O/f'skein_811_terminal_oldflux{c:02d}_split_lean_receipt.json';a=json.loads(p.read_text())
  for x in a['modules']:
   for k in ['source','olean']:
    assert pin(R/x[k]['path'])==x[k]
  old=pin(m)['sha256'];d=json.loads(m.read_text());d['statements_and_proofs_preserved']=False;d['statements_preserved']=True;d['large_ring_crosses_replaced_by_packed_kernel']=True;d['packed_producer']=pin(R/'aj/bench/skein_811_terminal_packed_product.py');m.write_text(json.dumps(d,indent=2)+'\n');a.setdefault('original_manifest_hash_before_metadata_refresh',old);a['manifest']=pin(m);a['provenance_metadata_refreshed']=True;a['metadata_refresher']=pin(pathlib.Path(__file__));p.write_text(json.dumps(a,indent=2)+'\n')
 p=O/'skein_811_terminal_oldflux07_11_lean_receipt.json';a=json.loads(p.read_text());a['receipts']=[pin(R/x['path'])for x in a['receipts']];a['packed_proof_metadata_refreshed']=True;a['metadata_refresher']=pin(pathlib.Path(__file__));p.write_text(json.dumps(a,indent=2)+'\n');print(json.dumps(pin(p)))
if __name__=='__main__':main()
