"""Discover/export first-order boundary fluxes for the two-index states.

The regular flux uses reciprocal factorials and has no moving support poles.
It directly identifies the [Z,added_top_term] state, avoiding Gaussian proof
provenance. The full fixed-Ahat certificate remains a separate obligation.
"""
import argparse
from functools import lru_cache
import json
from math import prod
from pathlib import Path
import sys
import time
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,load,lcm,save
from certificate_811_local import OUT
from certificate_811_channels import setup
from certificate_811_artifact import polynomial,rational
from rational_identity import flatten_terms


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--alpha',type=int,choices=[-1,2],default=-1)
    args=ap.parse_args();start=time.perf_counter();alpha=args.alpha
    p,_=setup(alpha);v,N,V,W=p.K.ring().gens();D=p.R.gen()
    state=load(str(OUT/f'channel_{alpha}_flat_state.sobj'))
    A=state['source_chart_transports'][0][0,0];B=state['source_chart_transports'][0][0,1]
    b0=(v*(v**2*V**2-1)*(v**2*V**2*W**2-1) if alpha==-1 else v*(v**2*V**2*W**2-1))
    b1=(V**2 if alpha==-1 else W**2)*(v**2-1)**2
    if -b0/b1!=A:raise ArithmeticError('first-order coefficient does not match exact source chart')
    rel,_=p.relative(1)
    gauge=p.L(D**2-V**2)*(D**2-W**2)/(v**2*D**4-1)*p.L(D)**(-2*alpha)
    denominator=p.L(lcm([f.denominator() for f in rel]))/gauge
    result=p.search_fixed([p.K(b0),p.K(b1)],16,[denominator])
    if result is None:raise ArithmeticError('bounded first-order discovery failed')
    g=result['certificates'][0]*p.rn
    if g(v*N)/b1!=B:raise ArithmeticError('first-order upper coefficient disagrees with source chart')
    terms=flatten_terms([p.L(b0),p.L(b1)*p.rn,-p.rk[0]*p.sk[0](g),g])
    T=terms[0].parent().ring();common=lcm([f.denominator() for f in terms]);polys=[T(common*f) for f in terms]
    if sum(polys)!=0:raise ArithmeticError('cleared first-order numerator identity failed')
    value=QQ(2);delta=value-value**(-1);qi=lambda m:(value**m-value**(-m))/delta
    @lru_cache(None)
    def fact(m):return prod((qi(j) for j in range(1,m+1)),start=QQ(1))
    def wt(j):return (-1 if alpha%2 and j%2 else 1)*value**(alpha*j*(j+1))
    def term(k,l,j):
        if j<max(k,l):return QQ(0)
        return wt(j)*qi(2*j+1)*fact(j+k)*fact(j+l)/(fact(j-k)*fact(j-l))
    def flux(k,l,j):
        if j<=max(k,l):return QQ(0)
        VV,WW,DD=value**k,value**l,value**j
        unit=(-value**4*VV**3*WW*delta*(DD**2-1) if alpha==-1 else WW/VV*delta*DD**(-2))
        return unit*wt(j)*fact(j+k)*fact(j+l)/(fact(j-k-1)*fact(j-l-1))
    points=windows=lower=0
    for n in range(5):
        for k in range(n+3):
            for l in range(n+3):
                a0=QQ(p.K(b0).numerator()(value,value**n,value**k,value**l))
                a1=QQ(p.K(b1).numerator()(value,value**n,value**k,value**l))
                if flux(k,l,0):raise ArithmeticError('lower flux is nonzero')
                lower+=1
                for j in range(n+1):
                    if a0*term(k,l,j)+a1*term(k+1,l,j)!=flux(k,l,j+1)-flux(k,l,j):
                        raise ArithmeticError(('regular first-order flux failed',n,k,l,j))
                    points+=1
                actual=sum(a0*term(k,l,j)+a1*term(k+1,l,j) for j in range(n+1))
                if actual!=flux(k,l,n+1):raise ArithmeticError('finite first-order boundary identity failed')
                windows+=1
    coefterms=flatten_terms([p.L(b0),p.L(b1),g])
    budgets=dict(per_variable_degree=[max(int(f.degree(x)) for f in polys) for x in T.gens()],
                 height_bound=int(sum(sum(abs(c) for c in f.coefficients()) for f in polys)),
                 monomial_counts=[len(f.dict()) for f in polys])
    payload=dict(alpha=alpha,variables=list(T.variable_names()),
                 coefficients=[rational(x) for x in coefterms[:2]],
                 current_reference_flux_multiplier=rational(coefterms[2]),
                 regular_flux_unit=('-v^4 V^3 W (v-v^-1)(D^2-1)' if alpha==-1 else
                                    '(W/V)(v-v^-1)D^-2'),
                 regular_flux_common='W_alpha(j)[j+k]![j+l]!rf(j-k-1)rf(j-l-1)',
                 first_order_boundary_identity='b0 Z(n,k,l)+b1 Z(n,k+1,l)=Phi(k,l,n+1)',
                 cleared_numerator_summands=[polynomial(x) for x in polys],
                 cleared_common_denominator=polynomial(common),budgets=budgets,
                 lower_endpoint_identity='rf(-k-1)=rf(-l-1)=0 at j=0',
                 upper_endpoint_identity='Phi(n+1)=g(D=vN)*summand(n+1,k,l), using '
                                         'reciprocal-factorial regularization, with no division by the summand',
                 source_state_index_transport='[[ -b0/b1, g(vN)/b1 ], '
                                              '[0, qn(n+k+2)*qn(n+1-k)]]',
                 source_state_l_transport='swap k and l in the index transport',
                 source_state_color_transport='[[1,1],[0,top_ratio]], valid when '
                                              'the top_ratio denominator is nonzero; cleared/support '
                                              'creation laws remain separate',
                 exact_pointwise_QQ_checks=points,exact_finite_sum_QQ_checks=windows,
                 lower_endpoint_QQ_checks=lower,exact_source_chart_match=True,
                 source_law_proved_in_Lean=False,fixed_Ahat_certified=False,
                 seconds=time.perf_counter()-start)
    path=OUT/f'channel_{alpha}_first_order_law.json';path.write_text(json.dumps(payload,separators=(',',':'))+'\n')
    save(dict(coefficients=[p.K(b0),p.K(b1)],current_reference_flux=g,identity_terms=terms,
              upper_scalar=g(v*N),source_chart_index=state['source_chart_transports'][0]),
         str(OUT/f'channel_{alpha}_first_order_law.sobj'))
    print(json.dumps(dict(alpha=alpha,budgets=budgets,pointwise_QQ_checks=points,finite_sum_QQ_checks=windows,
                          lower_QQ_checks=lower,bytes=path.stat().st_size,seconds=time.perf_counter()-start)),flush=True)


if __name__=='__main__':main()
