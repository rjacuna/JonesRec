"""Post-run audit against saved projected coordinates, never used as inputs."""
import sys,json,gzip,time
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'twobridge'))
from quantum_longitude import K,t,x,Y
st=time.perf_counter()
reference=json.loads(gzip.decompress((ROOT/'research/direct_insertion_action_62_20261017/projected_state.json.gz').read_bytes()))['coordinates']
for j in range(9):
 computed=json.loads((HERE/f'cold/moment_{j}.json').read_text())
 for s in ('U','V'):
  p=Y(sum(c*K(t)**a*K(x)**(b+bp)*Y.gen()**d for a,b,bp,d,c in computed[s]))
  assert p==Y(reference[s][j]),(s,j)
r={'exact_projected_coordinates_checked':18,'seconds':time.perf_counter()-st,'reference_used_only_after_cold_run_completed':True}
with (HERE/'all_moments_check.json').open('x') as f:json.dump(r,f,indent=2)
print(json.dumps(r))
