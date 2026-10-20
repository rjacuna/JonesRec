"""Source-pinned exact differential checks for the new Lean scalar bridges."""
import hashlib, importlib.util, json, sys
from pathlib import Path
from sage.all import QQ
ROOT=Path(__file__).resolve().parents[2]
source=ROOT/'twobridge/symbolic_fusion_runtime/generic.py'
spec=importlib.util.spec_from_file_location('generic',source)
g=importlib.util.module_from_spec(spec);sys.modules['generic']=g;spec.loader.exec_module(g)
path=source.with_name('descent.py')
spec=importlib.util.spec_from_file_location('descent',path)
d=importlib.util.module_from_spec(spec);spec.loader.exec_module(d)
A=QQ(2)
def qint(n): return (A**(2*n)-A**(-2*n))/(A**2-A**-2)
def fact(n):
    assert n>=0
    result=QQ(1)
    for k in range(1,n+1): result*=qint(k)
    return result

def theta(a,b,c):
    m,n,p=(a+b-c)//2,(b+c-a)//2,(a+c-b)//2
    return (-1)**(m+n+p)*fact(m+n+p+1)*fact(m)*fact(n)*fact(p)/(fact(m+n)*fact(n+p)*fact(m+p))
def scalar(a,b,i,c,e,j):
    low=[(a+b+i)//2,(e+c+i)//2,(a+e+j)//2,(c+b+j)//2]
    high=[(e+b+i+j)//2,(a+c+i+j)//2,(a+e+c+b)//2]
    lo,hi=max(low),min(high)
    pref=QQ(1)
    for h in high:
        for l in low: pref*=fact(h-l)
    for v in [a,e,i,c,b,j]: pref/=fact(v)
    total=QQ(0)
    for k in range(lo,hi+1):
        term=(-1)**k*fact(k+1)
        for l in low:term/=fact(k-l)
        for h in high:term/=fact(h-k)
        total+=term
    return pref*total*((-1)**j*qint(j+1))/(theta(a,e,j)*theta(b,c,j))
checks=[]
for args in [(2,2,2,2,2,2),(2,2,0,2,2,2),(2,2,2,2,2,0),(1,1,0,1,1,2),(2,2,4,2,2,2)]:
    value=g.recouple(*(g.label(v) for v in args))
    assert QQ(value(A=A,u=1,v=1))==scalar(*args)
    checks.append('recouple_'+str(args))
Z=g.A**2*g.u**2;W=g.A**2*g.v**4
for i in range(5):
    for j in range(4):
        value=g.A**(-3)*(1 if i==0 else Z**i+Z**-i)*(1 if j==0 else W**j+W**-j)
        out=d.descend(value)
        restored=sum(c*g.A**e*(-(Z+1/Z))**(b+bp)*(-(W+1/W))**k for (e,b,bp,k),c in out.items())
        assert restored==value
        checks.append(f'descent_orbit_{i}_{j}')
for label,value in [('odd_lattice',g.u),('not_weyl_invariant',Z),('not_laurent',1/(1+g.u))]:
    try:d.descend(value)
    except ValueError:pass
    else:raise AssertionError(label+' accepted')
    checks.append(label+'_rejected')
record={'status':'passed','checks':checks,'sources':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in (source,path)},'assurance':'Finite exact Sage differential checks, not a general execution proof.'}
(ROOT/'lean/validation/skeinuv-sage-descent-recoupling-2026-10-20.json').write_text(json.dumps(record,indent=2)+'\n')
print('SAGE_DESCENT_RECOUPLING_PASS',len(checks))
