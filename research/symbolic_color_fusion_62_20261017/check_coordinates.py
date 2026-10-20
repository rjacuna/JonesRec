"""Post-benchmark comparison; reference coordinates never feed the evaluator."""
import json,gzip,time
from pathlib import Path
p=Path(__file__).resolve().parent;root=p.parents[1];start=time.perf_counter()
from sage.all import matrix
import sys
sys.path.insert(0,str(root/'twobridge'))
from quantum_longitude import K,t,x,Y
actual=json.loads((p/'measured/columns.json').read_text())
expected=json.loads(gzip.decompress((root/'research/direct_insertion_action_62_20261017/projected_state.json.gz').read_bytes()))['coordinates']
for side in ('U','V'):
 for j in range(9):
  poly=Y(sum(c*K(t)**a*K(x)**(b+bp)*Y.gen()**d for a,b,bp,d,c in actual[side][j]))
  assert poly==Y(expected[side][j]),(side,j)
result={'all_18_initial_coordinates_equal':True,'seconds':time.perf_counter()-start,'reference_read_only_after_cold_run_completed':True}
with (p/'coordinate_audit.json').open('x') as f:json.dump(result,f,indent=2)
print(json.dumps(result))
