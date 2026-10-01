"""Cheap specialized Ore quotient profiling; discovery evidence only.

Run under Sage with one or more factor_scout JSON files. The supplied modular
factor is divided into the stored operator exactly over F_p(Q). This does not
assert a symbolic-q factor or pointwise annihilation theorem.
"""
import json
import time
from sage.all import GF, PolynomialRing, lcm, gcd


def quotient_profile(P, report):
    if not P:
        raise ValueError('nonzero input operator required')
    prime, g = report['prime'], report['q_sample']
    F = GF(prime)
    A = PolynomialRing(F, 'Q')
    Q = A.gen()
    K = A.fraction_field()
    g = F(g)
    if not g:
        raise ValueError('nonzero q specialization required')
    p = [A(0)]*(1+max(b for b,j,e in P))
    for (b,j,e),c in P.items():
        p[b] += F(c)*g**e*Q**j
    if report['kernel_dimension'] != 1:
        raise ValueError('this probe requires a one-dimensional supplied factor')
    cells, v = report['cells'], report['kernel_basis'][0]
    b = [A(0)]*(1+max(i for i,j in cells))
    for (i,j),c in zip(cells,v):
        b[i] += F(c)*Q**j
    if not any(b):
        raise ValueError('supplied factor is zero')
    content = gcd(b)
    b = [a//content for a in b]
    while b and not b[-1]: b.pop()
    def shift(a,n):
        a=K(a)
        return K(a.numerator()(g**n*Q))/K(a.denominator()(g**n*Q))
    r=list(map(K,p))
    while r and not r[-1]: r.pop()
    t=[K(0)]*max(0,len(r)-len(b)+1)
    start=time.perf_counter()
    while len(r)>=len(b):
        j=len(r)-len(b)
        z=r[-1]/shift(b[-1],j)
        t[j]+=z
        for i,bi in enumerate(b): r[j+i]-=z*shift(bi,j)
        while r and not r[-1]:r.pop()
    seconds=time.perf_counter()-start
    if r:
        raise ArithmeticError('supplied scout factor does not right-divide P at this specialization')
    den=lcm([a.denominator() for a in t])
    tp=[A(K(den)*a) for a in t]
    tc=gcd(tp)
    tp=[a//tc for a in tp]
    def poly(a):
        return dict(degree=int(a.degree()), terms=[[int(i),int(c)] for i,c in a.dict().items()],
                    factors=[dict(degree=int(f.degree()),multiplicity=int(m),
                                  coefficients=[int(c) for c in f.list()]) for f,m in a.factor()])
    monic=[a/t[-1] for a in t]
    overlaps=[]
    for i in range(len(tp)):
        for j in range(i+1,len(tp)):
            for shift_order in range(-6,7):
                common=gcd(tp[i],A(tp[j](g**shift_order*Q)))
                if common.degree()>0:
                    overlaps.append(dict(left=i,right=j,shift=shift_order,degree=int(common.degree())))
    # Bounded rational-gauge Riccati search; exact substitution checks hits.
    riccati=[]
    search_start=time.perf_counter()
    Zring=PolynomialRing(F,'z')
    gauges=[K(1)] if len(monic)==3 else []
    for overlap in overlaps:
        if overlap['left']==0 and overlap['right']==2:
            common=gcd(tp[0],A(tp[2](g**overlap['shift']*Q)))
            for s in [-2,-1,1,2]:
                gauges.extend([K(common)/K(common(g**s*Q)),K(common(g**s*Q))/K(common)])
    seen=set()
    for gauge in gauges:
        for j in range(-8,9):
            rr=K(Q)**j*gauge
            quad=[K(monic[0]),K(monic[1])*rr,rr*shift(rr,1)]
            roots=[]
            for point in [2,3,5,7,11]:
                if all(a.denominator()(F(point)) for a in quad):
                    test=Zring([a.numerator()(F(point))/a.denominator()(F(point)) for a in quad])
                    if test:
                        roots=[c for c,m in test.roots() if c]
                        break
            for c in roots:
                if quad[0]+c*quad[1]+c**2*quad[2]:continue
                rfirst=c*rr
                key=str(rfirst)
                if key in seen:continue
                seen.add(key)
                riccati.append(dict(q_power=j,scalar=int(c),numerator=poly(rfirst.numerator()),
                    denominator=poly(rfirst.denominator())))
    search_seconds=time.perf_counter()-search_start
    return dict(scope='specialized discovery only; no symbolic or annihilation claim',
        prime=prime,q_sample=int(g),division_seconds=seconds,
        input_order=len(p)-1,factor_order=len(b)-1,quotient_order=len(t)-1,
        shifted_coefficient_gcds=overlaps,
        bounded_riccati_seconds=search_seconds,bounded_riccati_hits=riccati,
        factor_content=poly(content),factor_coefficient_degrees=[int(a.degree()) for a in b],
        cleared_quotient_content=poly(tc),cleared_quotient_denominator=poly(den),
        primitive_quotient_coefficients=[poly(a) for a in tp],
        monic_quotient_coefficients=[dict(numerator=poly(a.numerator()),denominator=poly(a.denominator())) for a in monic])


def main(argv=None):
    import argparse
    from pathlib import Path
    from pretty import load
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('scout',nargs='+',type=Path)
    ap.add_argument('--output',required=True,type=Path)
    args=ap.parse_args(argv)
    results=[]
    for path in args.scout:
        d=json.loads(path.read_text())
        P,_=load(d['knot'],'C')
        for r in d['reports']:
            if r['kernel_dimension']==1:
                profile=quotient_profile(P,r)
                profile['knot']=d['knot']
                results.append(profile)
                print(json.dumps(dict(knot=d['knot'],q=r['q_sample'],seconds=profile['division_seconds'],
                    quotient_order=profile['quotient_order'],
                    primitive_degrees=[a['degree'] for a in profile['primitive_quotient_coefficients']],
                    monic_degrees=[(a['numerator']['degree'],a['denominator']['degree']) for a in profile['monic_quotient_coefficients']])),flush=True)
    args.output.write_text(json.dumps(results,indent=2))


if __name__=='__main__':main()
