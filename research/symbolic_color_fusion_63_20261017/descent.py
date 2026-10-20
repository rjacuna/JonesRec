"""Exact Weyl-invariant Laurent descent to the boundary characters x,y."""
from collections import defaultdict
from fractions import Fraction
from generic import F

def chebyshev(n):
    # z^n+z^-n as a polynomial in x=-(z+z^-1); n=0 uses 1.
    if n==0:return {0:1}
    a={0:2};b={1:-1}
    for k in range(1,n):
        c=defaultdict(int)
        for e,v in b.items():c[e+1]-=v
        for e,v in a.items():c[e]-=v
        a,b=b,{e:v for e,v in c.items() if v}
    return b

def descend(value):
    value=F(value);den=value.denominator().dict()
    if len(den)!=1:raise ValueError('result is not Laurent before character descent')
    (de,du,dv),dc=next(iter(den.items()));groups={}
    for (e,i,j),c in value.numerator().dict().items():
        e,i,j=e-de,i-du,j-dv
        if i%2 or j%4:raise ValueError('unexpected boundary-character lattice')
        i//=2;j//=4;e-=2*i+2*j
        q=c/dc
        groups.setdefault((i,j),{})[e]=Fraction(int(q.numerator()),int(q.denominator()))
    out=defaultdict(Fraction)
    for i,j in {(abs(i),abs(j)) for i,j in groups}:
        coeff=groups.get((i,j),{})
        for ii in {i,-i}:
            for jj in {j,-j}:
                if groups.get((ii,jj),{})!=coeff:raise ValueError('Weyl-invariance failure')
        for e,c in coeff.items():
            for b,cb in chebyshev(i).items():
                for d,cd in chebyshev(j).items():out[e,b,0,d]+=c*cb*cd
    if any(c.denominator!=1 for c in out.values()):raise ValueError('nonintegral character polynomial')
    return {m:int(c) for m,c in out.items() if c}
