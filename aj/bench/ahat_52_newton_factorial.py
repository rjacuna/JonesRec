"""Replay a symmetric-factorial form of the proved 5_2 Newton source.

The Newton factorial sum conversion is kernel-proved. This script's further
monomial/twist simplification and the final operator certificate still need
kernel proofs. No guessed recurrence is an input to the source comparison.
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'aj'))
sys.path.insert(0, str(ROOT / 'skein'))
from knot_sum import Compiler, Expr, expr, node, var, qfac, times, evaluate


def source():
    n, c, e, k = map(var, ('n', 'c', 'e', 'k'))
    exponent = 4*e*(e+1)-6*c*(c+1)-4*n*(n+2)
    body = (node('sign', c+k)*node('Apow', exponent)*
            node('qint', 2*e+1)*node('qint', 2*c+1)*
            qfac(c+k)*qfac(e+k)*qfac(n-k)/
            times([node('qint', n+1), qfac(c-k), qfac(e-k),
                   qfac(k), qfac(k), qfac(n+k+1)]))
    inner = Expr('sum', ('k', expr(0), node('min', c, e)+1, expr(1), body))
    middle = Expr('sum', ('e', expr(0), n+1, expr(1), inner))
    return Expr('sum', ('c', expr(0), n+1, expr(1), middle))


def replay(max_color=3):
    import recoupling as engine
    actual = Compiler().compile([2,2,-1,-1,2], 4,
                                collapse_runs=True, simplify_support=True)
    proposed = source()
    for n in range(max_color+1):
        expected = evaluate(actual, n, engine.A)
        value = evaluate(proposed, n, engine.A)
        assert value == expected, ('source mismatch', n)
        print(f'5_2 color {n+1}: exact factorial/actual-source equality', flush=True)
    return proposed


def setup():
    """Interior shift system in v=A^2, with N=v^n (Q=N^-2)."""
    from sage.all import QQ, PolynomialRing
    from multitelescoping import Problem
    B = PolynomialRing(QQ, names=('v', 'N'))
    K = B.fraction_field()
    R = PolynomialRing(K, names=('C', 'D', 'V'))
    L = R.fraction_field()
    # Cancel in a flat QQ ring first. Raw nested fractions leave spurious
    # (v-v^-1) factors, and Sage/Singular's nested gcd can fail on them.
    T=PolynomialRing(QQ,names=('v','N','C','D','V'))
    M=T.fraction_field()
    v,N,C,D,V=map(M,T.gens())
    def qi(x):
        return (x-1/x)/(v-1/v)
    rn = N**(-4)*v**(-6)*qi(v*N/V)*qi(v*N)/(qi(v**2*N*V)*qi(v**2*N))
    rc = -C**(-6)*v**(-6)*qi(v**3*C**2)*qi(v*C*V)/(qi(v*C**2)*qi(v*C/V))
    re = D**4*v**4*qi(v**3*D**2)*qi(v*D*V)/(qi(v*D**2)*qi(v*D/V))
    rk = -qi(v*C*V)*qi(v*D*V)*qi(C/V)*qi(D/V)/(qi(v*V)**2*qi(N/V)*qi(v**2*N*V))
    def nest(f):
        f=M(f)
        def poly(p):
            out=R(0)
            for es,c in p.dict().items():
                out+=K(c*B.gen(0)**es[0]*B.gen(1)**es[1])*R.monomial(*es[2:])
            return out
        return L(poly(f.numerator()))/poly(f.denominator())
    rn,rc,re,rk=map(nest,(rn,rc,re,rk))
    v,N=B.gens()
    def sn(f):
        f=L(f)
        def poly(p):
            return R({e: K(c.numerator()(v,v*N))/K(c.denominator()(v,v*N))
                      for e,c in p.dict().items()})
        return L(poly(f.numerator()))/poly(f.denominator())
    def shift(i):
        def sk(f):
            f=L(f); xs=list(map(L,R.gens())); xs[i]*=v
            return L(f.numerator()(*xs))/f.denominator()(*xs)
        return sk
    p=Problem(R,rn,[rc,re,rk],sn,[shift(i) for i in range(3)])
    from pretty import load
    u,_=load('5_2','A')
    a=[K(sum(c*v**(-2*e)*N**(-2*j) for (b,j,e),c in u.items() if b==i))
       for i in range(max(b for b,j,e in u)+1)]
    return p,a


def ratio_replay():
    """Validate all four ratios independently against Expr factorial shifts."""
    from knot_hypergeom import Term
    from sage.all import PolynomialRing, QQ
    p,_=setup()
    term=Term(source())
    # Compare in A variables; substituting v=A^2 is injective here.
    T=PolynomialRing(QQ,names=('A','N','C','D','V')); A,N,C,D,V=T.gens()
    L=T.fraction_field()
    def lift(f):
        f=p.L(f)
        def coeff(c):
            return L(c.numerator()(A**2,N**2))/c.denominator()(A**2,N**2)
        def poly(x):
            return sum(coeff(c)*C**(2*e[0])*D**(2*e[1])*V**(2*e[2])
                       for e,c in x.dict().items())
        return poly(f.numerator())/poly(f.denominator())
    for name,ratio in zip(('n','c','e','k'),[p.rn]+p.rk):
        scalar,parts=term.ratio_factors(name,1)
        original=scalar
        for index,power in parts.items(): original*=term.quantum_integer(index)**power
        xs=[A,N,C,D,V]
        original=L(original.numerator()(*xs))/original.denominator()(*xs)
        assert original==lift(ratio), ('shift mismatch', name)
        print(f'{name}: independently verified symbolic factorial shift ratio',flush=True)
    return p


def fixed_probe(degree, prime=1000003, channel_gauge=False):
    """Finite-field diagnostic for this fixed Ahat, never a nonexistence proof."""
    from itertools import product
    from math import prod
    from sage.all import GF, PolynomialRing, lcm, matrix, vector
    import time
    start=time.perf_counter()
    p,a=setup(); F=GF(prime); v,N=F(2),F(3)
    S=PolynomialRing(F,names=p.R.variable_names()); L=S.fraction_field()
    def coeff(c):
        c=p.K(c)
        return F(c.numerator().change_ring(F)(v,N))/c.denominator().change_ring(F)(v,N)
    def poly(x): return S({e:coeff(c) for e,c in x.dict().items()})
    def spec(f):
        f=p.L(f)
        return L(poly(f.numerator()))/poly(f.denominator())
    rel,rho=p.relative(len(a)-1)
    target=sum(coeff(c)*spec(r) for c,r in zip(a,rel))
    ds=[lcm([spec(r).denominator() for r in rel])]*3
    images=[[spec(shift(p.L(x))) for x in p.R.gens()] for shift in p.sk]
    C,D,V=S.gens()
    gauges=([L(C**6*(C**2-V**2))/(v**2*C**4-1),
             L(D**2-V**2)/(D**4*(v**2*D**4-1)),L(1)]
            if channel_gauge else [L(1)]*3)
    monomials=[prod((x**e for x,e in zip(S.gens(),es)),start=S(1))
               for es in product(range(degree+1),repeat=3) if sum(es)<=degree]
    differences=[]
    for r,xs,d,gauge in zip(map(spec,rho),images,ds,gauges):
        for m in monomials:
            b=gauge*m/d
            shifted=L(b.numerator()(*xs))/b.denominator()(*xs)
            differences.append(r*shifted-b)
    common=lcm([x.denominator() for x in [target]+differences])
    rhs=S(target*common); polys=[S(x*common) for x in differences]
    support=sorted(set(rhs.dict()).union(*(set(x.dict()) for x in polys)))
    M=matrix(F,[[x.dict().get(e,0) for x in polys] for e in support])
    b=vector(F,[rhs.dict().get(e,0) for e in support])
    rank=M.rank(); augmented=M.augment(matrix(F,len(b),1,list(b))).rank()
    report=dict(degree=degree,prime=prime,channel_gauge=channel_gauge,
                parameters=dict(v=int(v),N=int(N)),
                matrix_shape=list(map(int,M.dimensions())),rank=int(rank),
                augmented_rank=int(augmented),consistent=rank==augmented,
                generic_nonexistence_certified=False,boundaries_certified=False,
                seconds=time.perf_counter()-start)
    print(report,flush=True)
    return report


if __name__ == '__main__':
    if len(sys.argv)>1 and sys.argv[1]=='--probe':
        fixed_probe(int(sys.argv[2]), channel_gauge='--channel-gauge' in sys.argv)
        sys.exit(0)
    replay(int(sys.argv[1]) if len(sys.argv)>1 else 3)
    ratio_replay()
    print('Finite replay passed; actual Jones AnnAll still unproved.', flush=True)
