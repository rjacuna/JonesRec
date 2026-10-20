"""Check newly generated powers against saved independent fusion-channel data.

The sector test is exact in A. Its overall framing factor is fixed by j=0;
powers 9 and 10 then test genuinely new recurrence output, beyond cached seeds.
"""
import sys,json,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'twobridge'))
from quantum_longitude import K,t,x,Y
start=time.perf_counter();raw=json.loads((HERE/'measured/generated.json').read_text())
eigen=lambda d:-K(t)**(2*d+2)-K(t)**(-2*d-2)
checks=[]
for side in ('U','V'):
 saved=json.loads((ROOT/f'research/lower_insertion_62_20261017/{side}_channels.json').read_text())
 weights={d:K(c.replace('A','t')) for d,c in saved['moments']}
 def value(j):return K(Y(raw[side][j])(y=eigen(8)))(x=eigen(7))
 alpha=value(0)/sum(weights.values())
 for j in (9,10):
  expected=alpha*sum(c*eigen(d)**j for d,c in weights.items())
  assert value(j)==expected,(side,j)
  checks.append([side,j])
r={'exact_in_A':True,'checks':checks,'sector':[7,7,8],'framing_normalization':'fixed at j=0','seconds':time.perf_counter()-start,'fusion_data_recomputed':False}
with (HERE/'new_power_checks.json').open('x') as f:json.dump(r,f,indent=2)
print(json.dumps(r),flush=True)
