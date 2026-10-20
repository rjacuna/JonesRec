"""Additional independent reference check, performed after cold construction."""
import sys,json,time
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1];sys.path.insert(0,str(HERE))
start=time.perf_counter()
actual=json.loads((HERE/'measured/columns.json').read_text())
reference=json.loads((ROOT/'research/compressed_annular_action_52_20261017/initial_states.json').read_text())
for side in ('U','V'):
 for j in range(5):
  assert {tuple(r[:4]):r[4] for r in actual[side][j]}=={tuple(r[:4]):r[4] for r in reference[side][j]},(side,j)
result={'exact_five_coordinates_per_side':True,'seconds':time.perf_counter()-start,'reference_used_only_after_construction':True}
with (HERE/'five_coordinate_check.json').open('x') as f:json.dump(result,f,indent=2)
print(json.dumps(result))
