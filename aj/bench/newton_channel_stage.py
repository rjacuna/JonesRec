"""Discover local relations for a twisted Newton channel sum.

This stage uses the explicit source ratios, never an assumed Jones recurrence.
The upper flux zero is imposed algebraically. Support at the lower boundary
still requires a regular-product proof; probes are discovery diagnostics only.
"""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'aj'))
from sage.all import QQ, PolynomialRing, lcm, gcd, save
from multitelescoping import Problem


def setup(channel='e'):
    B=PolynomialRing(QQ,names=('v','N','V')); K=B.fraction_field()
    R=PolynomialRing(K,'D'); D=R.gen(); L=R.fraction_field()
    T=PolynomialRing(QQ,names=('v','N','V','D')); M=T.fraction_field()
    v,N,V,D=map(M,T.gens())
    qi=lambda x:(x-1/x)/(v-1/v)
    rk=qi(v*D*V)*qi(D/V)
    rd=qi(v**3*D**2)*qi(v*D*V)/(qi(v*D**2)*qi(v*D/V))
    if channel=='e': rd*=D**4*v**4
    elif channel=='c': rd*=-D**(-6)*v**(-6)
    else: raise ValueError('choose channel c or e')
    def nest(f):
        f=M(f)
        def poly(p):
            out=R(0)
            for es,c in p.dict().items():
                out+=K(c*B.gen(0)**es[0]*B.gen(1)**es[1]*B.gen(2)**es[2])*R.gen()**es[3]
            return out
        return L(poly(f.numerator()))/poly(f.denominator())
    rk,rd=map(nest,(rk,rd)); v,N,V=B.gens(); D=R.gen()
    def sn(f):
        f=L(f)
        def poly(p):
            return R({e:K(c.numerator()(v,N,v*V))/c.denominator()(v,N,v*V)
                      for e,c in p.dict().items()})
        return L(poly(f.numerator()))/poly(f.denominator())
    def sk(f):
        f=L(f)
        return L(f.numerator()(v*D))/f.denominator()(v*D)
    p=Problem(R,rk,[rd],sn,[sk])
    # Flux evaluated at e=n+1 vanishes. At the moving lower boundary the
    # D^2-V^2 factor compensates the e=k support transition after shifting.
    gauge=L(D**2-V**2)*(D-v*N)/(v**2*D**4-1)
    if channel=='e': gauge/=D**4
    else: gauge*=D**6
    return p,gauge


def run(channel,order,degree,exact=False):
    import time
    p,gauge=setup(channel); rel,_=p.relative(order)
    ds=[p.L(lcm([r.denominator() for r in rel]))/gauge]
    start=time.perf_counter()
    if exact:
        result=p.search(order,degree,denominators=ds)
        print(dict(channel=channel,order=order,degree=degree,
                   exact_identity_found=result is not None,
                   boundaries_certified=False,seconds=time.perf_counter()-start),flush=True)
        if result:
            assert p.verify(result['coefficients'],result['certificates'])
            d=lcm([a.denominator() for a in result['coefficients']])
            raw=[p.K.ring()(d*a) for a in result['coefficients']]
            content=gcd(raw); scale=p.K(d)/content
            result['coefficients']=[p.K(a/content) for a in raw]
            result['certificates']=[scale*b for b in result['certificates']]
            assert p.verify(result['coefficients'],result['certificates'])
            v,N,V=p.K.ring().gens(); b=result['certificates'][0]
            assert b(v*N)==0, 'upper rational flux not zero'
            result.update(lower_rational_flux_zero=b(1)==0,upper_rational_flux_zero=True,
                          source_support_proved=False)
            # Change from the k+2 reference term to the current term. The
            # factorial shift factors cancel all moving support poles.
            steps=[p.L(1),p.rn,p.rn*p.sn(p.rn)]
            regular=b*steps[-1]
            target=sum(a*s for a,s in zip(result['coefficients'],steps))
            assert target==p.rk[0]*p.sk[0](regular)-regular
            result.update(current_term_flux=regular,current_term_steps=steps,
                          current_term_identity_verified=True)
            out=ROOT/'out'/'holonomic_source'
            out.mkdir(parents=True,exist_ok=True)
            path=out/f'5_2_newton_{channel}_order{order}_degree{degree}.sobj'
            save(result,str(path))
            print(dict(saved=str(path),matrix_shape=list(map(int,result['matrix_shape'])),
                       certificate_degrees=[(int(b.numerator().degree()),int(b.denominator().degree()))
                                            for b in result['certificates']]),flush=True)
            print('coefficients:',[a.factor() for a in result['coefficients']],flush=True)
            print('flux:',b.factor(),flush=True)
            print('current-term flux:',regular.factor(),flush=True)
    else:
        result=p.probe(order,degree,dict(v=2,N=3,V=5),1000003,denominators=ds)
        result.update(channel=channel,seconds=time.perf_counter()-start)
        print(result,flush=True)
    return result


def replay(channel, result, max_color=6):
    """Exact sequence-law replay, including k=n and the zero extension."""
    from functools import lru_cache
    from math import prod
    v=QQ(2)
    qi=lambda m:(v**m-v**(-m))/(v-v**(-1))
    @lru_cache(None)
    def fact(m): return prod((qi(j) for j in range(1,m+1)),start=QQ(1))
    def weight(j):
        return v**(2*j*(j+1)) if channel=='e' else (-1)**j*v**(-3*j*(j+1))
    def term(k,j):
        return weight(j)*qi(2*j+1)*fact(j+k)/fact(j-k) if k<=j else QQ(0)
    def flux(n,k,j):
        if j<=k: return QQ(0)
        N,V,D=v**n,v**k,v**j
        polynomial=(D**2-v**2*N**2)*(v**2*N**2*D**2-1)
        unit=(-V*D**(-5)*(D**2-1) if channel=='e' else v**6*V**5*D)
        return weight(j)*unit*polynomial*fact(j+k)/fact(j-k-1)
    def value(n,k):
        return sum((term(k,j) for j in range(n+1)),QQ(0))
    checks=0; pointwise=0
    for n in range(max_color+1):
        for k in range(n+3):
            a=[QQ(x.numerator()(v,v**n,v**k))/x.denominator()(v,v**n,v**k)
               for x in result['coefficients']]
            residual=sum((x*value(n,k+i) for i,x in enumerate(a)),QQ(0))
            assert residual==0,('sequence-law mismatch',channel,n,k,residual)
            assert flux(n,k,0)==flux(n,k,n+1)==0
            for j in range(n+1):
                lhs=sum((x*term(k+i,j) for i,x in enumerate(a)),QQ(0))
                rhs=flux(n,k,j+1)-flux(n,k,j)
                assert lhs==rhs,('regular flux mismatch',channel,n,k,j)
                pointwise+=1
            checks+=1
    print(dict(channel=channel,exact_sequence_law_checks=checks,
               pointwise_regular_flux_checks=pointwise,
               includes_zero_extension=True,lean_source_law_proved=False),flush=True)
    return checks


def emit_lean(channel, result):
    from rational_identity import flatten_terms, lean_identity
    p,_=setup(channel)
    g=result['current_term_flux']
    terms=[p.L(a)*s for a,s in zip(result['coefficients'],result['current_term_steps'])]
    terms += [-p.rk[0]*p.sk[0](g), g]
    assert sum(terms)==0
    namespace='NewtonChannel'+channel.upper()
    code=lean_identity(flatten_terms(terms),namespace)
    code=code.replace('import Mathlib',
        'import Mathlib\n/-! Exact channel certificate algebra.\n'
        'Variables x0,x1,x2,x3 are v,N=v^n,V=v^k,D=v^channel.\n'
        'Source support, regular flux conversion, and endpoints remain obligations. -/')
    path=ROOT/'lean'/'JonesRec'/'QSeries'/(namespace+'.lean')
    path.write_text(code)
    print('Exported',str(path),flush=True)
    return path


if __name__=='__main__':
    result=run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),'--exact' in sys.argv)
    if '--exact' in sys.argv and result: replay(sys.argv[1],result)
    if '--emit-lean' in sys.argv and result: emit_lean(sys.argv[1],result)
