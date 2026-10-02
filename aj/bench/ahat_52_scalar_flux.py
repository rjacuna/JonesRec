"""Scalarize a specialized fixed-operator flux system to inspect rational poles.

This diagnostic never claims generic nonexistence or Jones annihilation.
Any reconstructed vector is checked in the original matrix equation.
"""
from pathlib import Path
import sys,time
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'aj'))
sys.path.insert(0,str(ROOT/'aj'/'bench'))
from sage.all import QQ, PolynomialRing, matrix, vector, lcm, save
from ore_algebra import OreAlgebra
from ore_algebra.ore_operator_1_1 import UnivariateOreOperatorOverUnivariateRing
from ahat_52_channel_state import setup


def run(solve=False):
    start=time.perf_counter(); s,a=setup(); target,rho=s.target(a)
    R=PolynomialRing(QQ,'V'); V=R.gen(); F=R.fraction_field()
    def coeff(c):
        c=s.K(c)
        return QQ(c.numerator()(2,3))/c.denominator()(2,3)
    def poly(p): return R({e:coeff(c) for e,c in p.dict().items()})
    def spec(f):
        f=s.L(f)
        return F(poly(f.numerator()))/poly(f.denominator())
    def shift(f):
        f=F(f)
        return F(f.numerator()(2*V))/f.denominator()(2*V)
    M=s.M.apply_map(spec).change_ring(F); rho=spec(rho)
    t=vector(F,list(map(spec,target)))
    C=(rho*M.transpose()).inverse(); h=C*t
    row=vector(F,[1]+[0]*(s.d-1)); d=F(0); rows=[row]; offsets=[d]
    for i in range(s.d):
        shifted=row.apply_map(shift)
        d=shifted*h+shift(d)
        row=shifted*C
        rows.append(row); offsets.append(d)
    RR=matrix(F,rows); kernel=RR.transpose().right_kernel()
    assert kernel.dimension()==1
    c=kernel.basis()[0]
    denominator=lcm([x.denominator() for x in c]); c=[F(x*denominator) for x in c]
    assert not any(vector(F,c)*RR)
    g=sum((x*y for x,y in zip(c,offsets)),F(0))
    OA=OreAlgebra(R,'QV',q=QQ(2)); QV=OA.gen()
    op=sum((OA(R(x))*QV**i for i,x in enumerate(c)),OA(0))
    print(dict(scalar_order=int(op.order()),coefficient_degrees=[int(R(x).degree()) for x in c],
               rhs_denominator_degree=int(g.denominator().degree()),
               scalarization_seconds=time.perf_counter()-start),flush=True)
    out=ROOT/'out'/'holonomic_source';out.mkdir(parents=True,exist_ok=True)
    save(dict(coefficients=c,rhs=g,rows=rows,offsets=offsets),str(out/'5_2_A_specialized_scalar_flux.sobj'))
    # Homogenize the rational forcing only to obtain a diagnostic pole bound.
    # No sequence or recurrence assumption is involved: this is a rational
    # functional equation for the unknown certificate coordinate.
    OAF=OA.change_ring(F)
    homogeneous=op if not g else (OAF.gen()-OAF(shift(g)/g))*op.change_ring(F)
    homogeneous=homogeneous.numerator().change_ring(R)
    # ore_algebra 0.5 currently calls R(Factorization(...)), which fails in
    # this Sage build. Expand that factorization explicitly. Special points
    # are handled by the characteristic polynomials below. No library is edited.
    primitive=UnivariateOreOperatorOverUnivariateRing._denominator_bound(homogeneous)
    u=R(primitive.expand())
    while u and u[0]==0: u=u//V
    # For an integer Laurent leading exponent alpha, a q-shift multiplies
    # its leading term by 2^alpha. Use that characteristic polynomial
    # directly; the library's J-conversion does not decode negative
    # q-exponents correctly here.
    Z=PolynomialRing(QQ,'z'); z=Z.gen()
    hc=[R(homogeneous[i]) for i in range(homogeneous.order()+1)]
    def integer_logs(poly):
        logs=[]
        for factor,_ in poly.factor():
            if factor.degree()!=1: continue
            root=QQ(-factor[0]/factor[1])
            if root<=0: continue
            num,den=map(int,(root.numerator(),root.denominator()))
            if num&(num-1)==0 and den&(den-1)==0:
                logs.append(num.bit_length()-den.bit_length())
        return logs
    lo=min(int(p.valuation()) for p in hc if p)
    hi=max(int(p.degree()) for p in hc if p)
    at_zero=integer_logs(sum((p[lo]*z**i for i,p in enumerate(hc)),Z(0)))
    at_infinity=integer_logs(sum((p[hi]*z**i for i,p in enumerate(hc)),Z(0)))
    exponent=min([0]+at_zero)
    db=u*V**(-exponent)
    degree=max(at_infinity)+int(db.degree()) if at_infinity else -1
    print(dict(specialized_denominator_degree=int(db.degree()),
               specialized_denominator=str(db),zero_exponents=at_zero,
               infinity_exponents=at_infinity,numerator_degree_bound=degree,
               seconds=time.perf_counter()-start),flush=True)
    if solve:
        solutions=op.rational_solutions(rhs=[g],denominator=db,degree=degree)
        particular=next((x[0]/x[1] for x in solutions if x[1]),None)
        if particular is None:
            print('No particular rational solution returned at this specialization.',flush=True)
            return None
        shifts=[particular]
        for _ in range(s.d-1): shifts.append(shift(shifts[-1]))
        b=matrix(F,rows[:s.d]).solve_right(vector(F,[x-y for x,y in zip(shifts,offsets)]))
        assert rho*M.transpose()*b.apply_map(shift)-b==t
        save(b,str(out/'5_2_A_specialized_vector_flux.sobj'))
        print(dict(original_vector_identity_verified=True,
                   vector_denominators=[str(x.denominator().factor()) for x in b],
                   seconds=time.perf_counter()-start),flush=True)
        return b


if __name__=='__main__': run('--solve' in sys.argv)
