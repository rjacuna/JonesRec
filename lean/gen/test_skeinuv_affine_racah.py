"""Full affine Racah sums: source Counter binding and exact specialization.
Longer intervals exercise the runtime beyond its former eight-step cutoff.
"""
import hashlib
import importlib.util
import json
import sys
from collections import Counter
from functools import lru_cache
from pathlib import Path
from sage.all import QQ

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT/'twobridge/symbolic_fusion_runtime/generic.py'
spec = importlib.util.spec_from_file_location('affine_racah_generic', SOURCE)
g = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = g
spec.loader.exec_module(g)
BaseRat = g.Rat
rows = []

class TracedRat(BaseRat):
    def value(self):
        rows.append((self.parity, Counter({l:e for l,e in self.facts.items() if e})))
        return super().value()

g.Rat = TracedRat
A = QQ(2)

def ev(l, a, b): return l[0]*a+l[1]*b+l[2]

def faces(args):
    a,b,i,c,d,j = args
    return ([(a+b+i)//2,(d+c+i)//2,(a+d+j)//2,(c+b+j)//2],
            [(d+b+i+j)//2,(a+c+i+j)//2,(a+d+c+b)//2])

def compile_row(args, k):
    # Independent compiler matching AffineRacah.summand: accumulate the
    # entire expression before doing any cancellation or grouped evaluation.
    a,b,i,c,d,j = args
    low,high = faces(args)
    facts = Counter()
    parity = k+j
    def fact(l,e): facts[l] += e
    for h in high:
        for l in low: fact(h-l,1)
    for l in (a,d,i,c,b,j): fact(l,-1)
    fact(k+1,1)
    for l in low: fact(k-l,-1)
    for h in high: fact(h-k,-1)
    fact(j+1,1); fact(j,-1)
    for x,y,z in ((a,d,j),(b,c,j)):
        m,n,p = (x+y-z)//2,(y+z-x)//2,(x+z-y)//2
        parity -= m+n+p
        for l in (m+n+p+1,m,n,p): fact(l,-1)
        for l in (m+n,n+p,m+p): fact(l,1)
    return parity, Counter({l:e for l,e in facts.items() if e})

@lru_cache(None)
def qfact(n):
    assert n >= 0
    ans=QQ(1)
    for k in range(1,n+1): ans *= (A**(2*k)-A**(-2*k))/(A**2-A**-2)
    return ans

def theta(x,y,z):
    m,n,p=(x+y-z)//2,(y+z-x)//2,(x+z-y)//2
    return (-1)**(m+n+p)*qfact(m+n+p+1)*qfact(m)*qfact(n)*qfact(p)/(qfact(m+n)*qfact(n+p)*qfact(m+p))

def integer_scalar(args):
    a,b,i,c,d,j=args
    if any((x+y+z)%2 or min(x+y-z,y+z-x,x+z-y)<0
           for x,y,z in ((a,b,i),(c,d,i),(a,d,j),(b,c,j))): return QQ(0)
    low=[(a+b+i)//2,(d+c+i)//2,(a+d+j)//2,(c+b+j)//2]
    high=[(d+b+i+j)//2,(a+c+i+j)//2,(a+d+c+b)//2]
    pref=QQ(1)
    for h in high:
        for l in low: pref*=qfact(h-l)
    for v in (a,d,i,c,b,j): pref/=qfact(v)
    ans=QQ(0)
    for k in range(max(low),min(high)+1):
        term=QQ((-1)**k)*qfact(k+1)
        for l in low: term/=qfact(k-l)
        for h in high: term/=qfact(h-k)
        ans+=term
    delta=(-1)**j*(A**(2*(j+1))-A**(-2*(j+1)))/(A**2-A**-2)
    return pref*ans*delta/(theta(a,d,j)*theta(b,c,j))

def row_integer(row,av,bv):
    parity,facts=row
    value=QQ(-1)**ev(parity,av,bv)
    for l,e in facts.items(): value*=qfact(ev(l,av,bv))**e
    return value

checks=[]
term_checks=0
for external in (g.L(2),g.L(2,2,2),g.L(0,2,4)):
    for i,j in ((0,0),(1,1),(2,1),(2,2),(3,2),(8,8),(9,9),(10,10)):
        args=(external,external,g.L(0,0,2*i),external,external,g.L(0,0,2*j))
        low,high=faces(args)
        lo,hi=max(low),min(high)
        count=(hi-lo).constant()
        assert 0<=count
        rows.clear()
        value=g.recouple(*args)
        expected=[compile_row(args,lo+k) for k in range(count+1)]
        assert rows==expected, args
        for av,bv in ((24,20),(28,24)):
            assert max(ev(l,av,bv) for l in low)==ev(lo,av,bv)
            assert min(ev(l,av,bv) for l in high)==ev(hi,av,bv)
            actual=QQ(value(A=A,u=A**av,v=A**bv))
            raw=sum(row_integer(row,av,bv) for row in expected)
            native=integer_scalar([ev(l,av,bv) for l in args])
            assert actual==raw==native, (args,av,bv)
            term_checks+=len(rows)
            checks.append({'labels':[list(l) for l in args], 'a':av,'b':bv,'terms':count+1})

rejections=[]
for name,args in (
    ('nonconstant_span',(g.L(2),)*6),
    ('odd_affine_sign',(g.aa,g.aa,g.L(0,0,2),g.aa,g.aa,g.L(0,0,2))),
):
    try: g.recouple(*args)
    except ValueError: rejections.append(name)
    else: raise AssertionError(name)
invalid=(g.L(0,0,0),g.L(0,0,0),g.L(0,0,2),g.L(0,0,0),g.L(0,0,0),g.L(0,0,0))
assert g.recouple(*invalid)==0
rejections.append('inadmissible_returns_zero')

# Compare the actual runtime and independent compiler for a ten-term sum.
uncapped=(g.L(2),g.L(2),g.L(0,0,18),g.L(2),g.L(2),g.L(0,0,18))
low,high=faces(uncapped)
lo,hi=max(low),min(high)
assert (hi-lo).constant()==9
for av,bv in ((24,20),(28,24)):
    raw=sum(row_integer(compile_row(uncapped,lo+k),av,bv) for k in range(10))
    actual=QQ(g.recouple(*uncapped)(A=A,u=A**av,v=A**bv))
    assert actual==raw==integer_scalar([ev(l,av,bv) for l in uncapped])

record={'status':'passed','full_sum_checks':len(checks),'summand_checks':term_checks,
        'checks':checks,'rejections':rejections,'uncapped_ten_term_checks':2,
        'sources':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
                   for p in (SOURCE,Path(__file__).resolve())},
        'assurance':'Exact source-Counter correspondence and rational specializations, not a universal Python execution proof. The Lean theorem and Python runtime cover every finite nonnegative constant span.'}
(ROOT/'lean/validation/skeinuv-affine-racah-sage-2026-10-20.json').write_text(json.dumps(record,indent=2)+'\n')
print('SAGE_AFFINE_RACAH_PASS',len(checks),'full sums;',term_checks,'summands;',len(rejections),'guards; 2 uncapped ten-term sums')
