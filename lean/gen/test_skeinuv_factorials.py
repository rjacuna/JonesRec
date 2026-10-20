"""Small exact correspondence tests; not a replacement for the Lean proofs."""
import hashlib,importlib.util,json,time
from pathlib import Path
from sage.all import QQ
ROOT=Path(__file__).resolve().parents[2]
source=ROOT/'twobridge/symbolic_fusion_runtime/generic.py'
spec=importlib.util.spec_from_file_location('skeinuv_generic',source)
g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
A=QQ(2);a,b=5,2

def qi(n):return (A**(2*n)-A**(-2*n))/(A**2-A**-2)
def fact(n):
 assert n>=0
 result=QQ(1)
 for i in range(1,n+1):result*=qi(i)
 return result
def evaluate(value):return QQ(value(A=A,u=A**a,v=A**b))
checks=[]
for n in range(6):
 r=g.Rat().fact(n)
 assert evaluate(r.value())==fact(n)
 checks.append('constant_factorial_'+str(n))
for lo,hi in [(g.L(2,0,-3),g.L(2,0,0)),(g.L(0,2,-3),g.L(0,2,1))]:
 r=g.Rat().fact(lo,-1).fact(hi)
 nlo=lo[0]*a+lo[1]*b+lo[2];nhi=hi[0]*a+hi[1]*b+hi[2]
 assert evaluate(r.value())==fact(nhi)/fact(nlo)
 checks.append('balanced_affine_group_'+str(tuple(lo)))
try:g.Rat().fact(g.L(1,0,0)).value()
except ValueError as e:assert 'uncancelled generic factorial' in str(e)
else:raise AssertionError('unbalanced affine group accepted')
checks.append('unbalanced_group_rejected')
result={'date':'2026-10-20','time':time.time(),'source':str(source.relative_to(ROOT)),'sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'checks':checks,'status':'passed','assurance':'Exact finite Sage correspondence tests, not a proof of Python execution in general.'}
(ROOT/'lean/validation/skeinuv-sage-factorials-2026-10-20.json').write_text(json.dumps(result,indent=2)+'\n')
print('SAGE_FACTORIAL_CORRESPONDENCE_PASS',len(checks),'exact checks')
