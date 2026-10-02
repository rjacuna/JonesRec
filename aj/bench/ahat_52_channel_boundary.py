"""Exact all-color upper-tail algebra for the actual-channel 5_2 flux.

At k=n+t, only j=n+t,...,n+d occur in color n+d, with 0<=t<=d<=4.
Cancel the common factor v^(-3*n^2-5*n) [2n]!/[n]!^2 explicitly.
The remaining identity is rational in v,N=v^n, with no finite-window
annihilation assumption. Source-to-normalized-tail bookkeeping still needs
its Lean proof; the generated module certifies only the rational identity.
"""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'aj'))
from sage.all import QQ,PolynomialRing,prod,save
from bench.ahat_52_channel_data import certificate
from rational_identity import flatten_terms,lean_identity


def setup():
    s,a,result=certificate()
    R=PolynomialRing(QQ,names=('v','N'));F=R.fraction_field();v,N=map(F,R.gens())
    def project(f):
        f=flatten_terms([s.L(f)])[0]
        return F(f.numerator()(v,N,N))/f.denominator()(v,N,N)
    a=list(map(project,a));bottom=project(result['flux'][0])
    qi=lambda x:(x-1/x)/(v-1/v)
    fact=lambda m:prod((qi(v**i) for i in range(1,m+1)),F(1))
    rising=lambda x,m:prod((qi(v**i*x) for i in range(1,m+1)),F(1))
    def window(d,t):
        h=(-1)**t*N**(-4*d)*v**(-2*d*(d+2))*fact(d-t)/(
            qi(v**(d+1)*N)*rising(N,t)**2*rising(N**2,d+t+1))
        c=sum(((-1)**l*N**(-6*l)*v**(-3*l*(l+1))*qi(v**(2*l+1)*N**2)*
               rising(N**2,l+t)/fact(l-t) for l in range(t,d+1)),F(0))
        e=sum((N**(4*l)*v**(2*l*(l+1))*qi(v**(2*l+1)*N**2)*
               rising(N**2,l+t)/fact(l-t) for l in range(t,d+1)),F(0))
        return h*c*e
    terms=[bottom*window(0,0)]+[a[d]*window(d,t) for t in range(5) for d in range(t,5)]
    assert sum(terms)==0,'upper tail does not cancel the interior flux'
    return F,window,terms


def replay(window,max_n=5):
    v=QQ(2);qi=lambda m:(v**m-v**(-m))/(v-v**(-1))
    fact=lambda m:prod((qi(i) for i in range(1,m+1)),QQ(1))
    checks=0
    for n in range(max_n+1):
        common=v**(-3*n*n-5*n)*fact(2*n)/fact(n)**2
        for t in range(5):
            for d in range(t,5):
                k=n+t
                h=(-1)**k*v**(-2*(n+d)*(n+d+2))*fact(d-t)/(
                    qi(n+d+1)*fact(k)**2*fact(2*n+d+t+1))
                c=sum(((-1)**j*v**(-3*j*(j+1))*qi(2*j+1)*fact(j+k)/fact(j-k)
                       for j in range(k,n+d+1)),QQ(0))
                e=sum((v**(2*j*(j+1))*qi(2*j+1)*fact(j+k)/fact(j-k)
                       for j in range(k,n+d+1)),QQ(0))
                f=window(d,t)
                expected=common*QQ(f.numerator()(v,v**n))/f.denominator()(v,v**n)
                assert h*c*e==expected,('boundary normalization mismatch',n,d,t)
                checks+=1
    print(dict(independent_tail_normalization_checks=checks),flush=True)


if __name__=='__main__':
    F,window,terms=setup();replay(window)
    print(dict(generic_upper_tail_identity_verified=True,
               source_normalization_kernel_proved=False,actual_Jones_AnnAll_proved=False),flush=True)
    if '--emit' in sys.argv:
        code=lean_identity(terms,'A52ChannelTop',factor_content=True)
        code=code.replace('import Mathlib\n','import Mathlib\n/-! All-color upper-tail rational algebra; source normalization is separate. -/\n')
        path=ROOT/'lean/JonesRec/Ore/Check/Ann/A52ChannelTop.lean'
        if not path.exists() or path.read_text()!=code:path.write_text(code)
        print(dict(path=str(path),bytes=len(code)),flush=True)
