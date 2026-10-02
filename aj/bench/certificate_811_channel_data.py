"""Portable exact regular two-index channel laws, with support replay.

The JSON includes cleared polynomial summands/degree and height budgets for
kernel modular verification. Numeric source replay is not the Lean source
proof, which remains an explicit obligation.
"""
import argparse
from functools import lru_cache
import json
from math import prod
from pathlib import Path
import sys
import time
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'aj'))
from sage.all import QQ,load,lcm,gcd,save
from rational_identity import flatten_terms
from certificate_811_local import OUT
from certificate_811_channels import setup
from certificate_811_artifact import polynomial,rational


def normalized(alpha):
    p,_=setup(alpha)
    r=load(str(OUT/f'channel_{alpha}_order2_degree12.sobj'))
    if not p.verify(r['coefficients'],r['certificates']):
        raise ArithmeticError('original local channel certificate is invalid')
    d=lcm([a.denominator() for a in r['coefficients']])
    numerators=[p.K.ring()(d*a) for a in r['coefficients']]
    content=gcd(numerators)
    a=[p.K(x//content) for x in numerators]
    g=(p.K(d)/content)*r['certificates'][0]*p.rn*p.sn(p.rn)
    steps=[p.L(1),p.rn,p.rn*p.sn(p.rn)]
    if sum(x*s for x,s in zip(a,steps))!=p.rk[0]*p.sk[0](g)-g:
        raise ArithmeticError('current-reference regular identity failed')
    return p,a,g,steps


def replay(alpha,p,a,max_color):
    v=QQ(2);delta=v-v**(-1)
    qi=lambda m:(v**m-v**(-m))/delta
    @lru_cache(None)
    def fact(m):return prod((qi(i) for i in range(1,m+1)),start=QQ(1))
    def weight(j):return (-1 if alpha%2 and j%2 else 1)*v**(alpha*j*(j+1))
    def term(k,l,j):
        if j<max(k,l):return QQ(0)
        return weight(j)*qi(2*j+1)*fact(j+k)*fact(j+l)/(fact(j-k)*fact(j-l))
    def flux(n,k,l,j):
        if j<=max(k,l):return QQ(0)
        N,V,W,D=v**n,v**k,v**l,v**j
        common=(D**2-v**2*N**2)*(v**2*N**2*D**2-1)
        unit=(v**6*V**5*W*D**(-2)*delta*(D**2-1) if alpha==-1 else
              -V*W*D**(-4)*delta)
        return (weight(j)*unit*common*fact(j+k)*fact(j+l)/
                (fact(j-k-1)*fact(j-l-1)))
    points=windows=endpoints=0
    for n in range(max_color+1):
        for k in range(n+3):
            for l in range(n+3):
                cs=[QQ(c.numerator()(v,v**n,v**k,v**l))/c.denominator()(v,v**n,v**k,v**l)
                    for c in a]
                if flux(n,k,l,0)!=0 or flux(n,k,l,n+1)!=0:
                    raise ArithmeticError(('endpoint not zero',alpha,n,k,l))
                endpoints+=2
                for j in range(n+1):
                    lhs=sum(c*term(k+i,l,j) for i,c in enumerate(cs))
                    if lhs!=flux(n,k,l,j+1)-flux(n,k,l,j):
                        raise ArithmeticError(('regular support identity failed',alpha,n,k,l,j))
                    points+=1
                residual=sum(c*sum(term(k+i,l,j) for j in range(n+1)) for i,c in enumerate(cs))
                if residual:raise ArithmeticError(('channel sum residual',alpha,n,k,l))
                windows+=1
    return dict(exact_rational_pointwise_support_checks=points,
                exact_channel_sum_checks=windows,endpoint_checks=endpoints,
                includes_both_moving_lower_support_boundaries=True,
                includes_zero_extension=True)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--alpha',type=int,choices=[-1,2],default=-1)
    ap.add_argument('--max-color',type=int,default=4)
    args=ap.parse_args();start=time.perf_counter()
    p,a,g,steps=normalized(args.alpha)
    checks=replay(args.alpha,p,a,args.max_color)
    terms=flatten_terms([p.L(x)*s for x,s in zip(a,steps)]+[-p.rk[0]*p.sk[0](g),g])
    T=terms[0].parent().ring();common=lcm([x.denominator() for x in terms])
    polys=[T(common*x) for x in terms]
    if sum(polys)!=0:raise ArithmeticError('cleared numerator identity failed')
    coefficient_terms=flatten_terms([p.L(x) for x in a]+[g])
    budgets=dict(per_variable_degree=[max(int(f.degree(x)) for f in polys) for x in T.gens()],
                 height_bound=int(sum(sum(abs(c) for c in f.coefficients()) for f in polys)),
                 monomial_counts=[len(f.dict()) for f in polys])
    payload=dict(format='jonesrec_regular_two_index_channel_law_v1',alpha=args.alpha,
                 variables=list(T.variable_names()),coefficient_order='a0,a1,a2 multiplying Z(n,k+i,l)',
                 source='sum_j=0..n (-1)^(j if alpha odd) v^(alpha*j(j+1)) [2j+1] '
                        '[j+k]![j+l]! rf(j-k)rf(j-l), rf(m)=0 if m<0',
                 coefficients=[rational(x) for x in coefficient_terms[:3]],
                 current_reference_flux_multiplier=rational(coefficient_terms[3]),
                 regular_flux_unit=('v^6 V^5 W D^-2 (v-v^-1)(D^2-1)' if args.alpha==-1
                                    else '-V W D^-4 (v-v^-1)'),
                 regular_flux_common='W_alpha(j)(D^2-v^2N^2)(v^2N^2D^2-1) '
                                     '[j+k]![j+l]! rf(j-k-1)rf(j-l-1)',
                 rational_identity_terms=[rational(x) for x in terms],
                 cleared_common_denominator=polynomial(common),
                 cleared_numerator_summands=[polynomial(x) for x in polys],budgets=budgets,
                 lower_endpoint='rf(-k-1)=0 at j=0',
                 upper_endpoint='D=vN at j=n+1, so D^2-v^2N^2=0',
                 exact_symbolic_current_reference_identity_verified=True,
                 finite_source_replay=checks,source_law_proved_in_Lean=False,
                 fixed_Ahat_certified=False,seconds=time.perf_counter()-start)
    path=OUT/f'channel_{args.alpha}_regular_law.json'
    path.write_text(json.dumps(payload,separators=(',',':'))+'\n')
    save(dict(coefficients=a,current_reference_flux=g,identity_terms=terms),
         str(OUT/f'channel_{args.alpha}_regular_law.sobj'))
    print(json.dumps(dict(alpha=args.alpha,budgets=budgets,**checks,bytes=path.stat().st_size,
                          seconds=time.perf_counter()-start,source_law_proved_in_Lean=False)),flush=True)


if __name__=='__main__':main()
