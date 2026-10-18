"""Compare all frozen operator coefficients with the original termwise map."""
import gzip,json,sys
from pathlib import Path
root=Path(__file__).resolve().parents[2];sys.path.insert(0,str(root/'twobridge'))
from quantum_longitude import FM,tm,M,laurent_sum
path=root/'inputs/frozen_inputs.json.gz'
if not path.exists():path=root/'research/cloud_benchmark_20261016/frozen_inputs.json.gz'
rows=json.loads(gzip.decompress(path.read_bytes()))['families']
for family in rows:
 record=family['operator'];terms=[{} for _ in range(record['order']+1)]
 for b,j,e,c in record['coefficients']:
  key=(-4*(e-j),2*j);terms[b][key]=terms[b].get(key,0)+c
 for i,terms_i in enumerate(terms):
  actual=laurent_sum(terms_i)
  expected=sum((FM(c)*tm**(-4*(e-j))*M**(2*j) for b,j,e,c in record['coefficients'] if b==i),FM(0))
  assert actual==expected
  assert str(actual)==str(expected)
 print('EXACT_COEFFICIENTS',family['knot'],len(terms),flush=True)
