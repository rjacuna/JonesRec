"""Exact three-variable polynomial replay of a modular scalar flux.

v,N are deliberately specialized, but all three edge coordinates remain
formal.  This removes collocation uncertainty for this specialization.
It is not the characteristic-zero or all-index Ahat certificate.
"""
import argparse
import hashlib
import json
from math import prod
from pathlib import Path
import sys
import time
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,GF,PolynomialRing,lcm,save
from certificate_811_local import OUT
from pretty import load as load_operator


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('candidate',type=Path)
    args=ap.parse_args();start=time.perf_counter();c=load(str(args.candidate))
    rep=c['report'];F=GF(rep['prime']);v=F(rep['parameters']['v']);N=F(rep['parameters']['N'])
    S=PolynomialRing(F,names=('X1','X2','X3'));L=S.fraction_field();X=S.gens()
    network=load(str(OUT/'network_flat_state.sobj'))
    def poly(p):
        result={}
        for (ev,en,e1,e2,e3),coeff in p.dict().items():
            if any(e%2 for e in [e1,e2,e3]):raise ValueError('non-even edge coordinate in source connection')
            es=(e1//2,e2//2,e3//2)
            result[es]=result.get(es,F(0))+F(coeff)*v**ev*N**en
        return S(result)
    def scalar(f):return L(poly(f.numerator()))/poly(f.denominator())
    rn=scalar(network['scalar_color_ratio'])
    # Color substitution must precede specialization because N is formal
    # in every source shift; the index variables remain formal afterward.
    source_rn=network['scalar_color_ratio'];K=source_rn.parent();gens=list(map(K,K.ring().gens()))
    relatives=[L(1)]
    for r in range(rep['color_basis_count']-1):
        xs=list(gens);xs[1]*=gens[0]**r
        shifted=K(source_rn.numerator()(*xs))/source_rn.denominator()(*xs)
        relatives.append(relatives[-1]*scalar(shifted))
    order=rep['fixed_stored_Ahat_order']
    if rep['reference']=='highest':relatives=[f/relatives[order] for f in relatives]
    diagonal=[]
    for rho,M in zip(network['scalar_index_ratios'],network['transports'][:3]):
        f=rho*M[0,0]
        if rep['reference']=='highest':
            xs=list(gens);xs[1]*=gens[0]**order
            f=K(f.numerator()(*xs))/f.denominator()(*xs)
        diagonal.append(scalar(f))
    def shift(f,axis):
        xs=list(X);xs[axis]*=v**2
        return L(f.numerator()(*xs))/f.denominator()(*xs)
    poles=[]
    for axis in range(3):
        if rep['pole_power']%2:raise ValueError('odd flux direction pole')
        p=X[axis]**(rep['pole_power']//2)
        if rep['cross_poles']:
            if axis in [0,1]:p*=X[0]*X[1]-1
            if axis in [1,2]:p*=X[1]*X[2]-1
        poles.append(p)
    powers=c['powers'];width=len(powers);solution=c.get('solution',c.get('flux'))
    fluxes=[];terms=[]
    for axis in range(3):
        flux=L(0)
        for color in range(rep['color_basis_count']):
            offset=(axis*rep['color_basis_count']+color)*width
            numerator=S({tuple(e//2 for e in es):solution[offset+j]
                         for j,es in enumerate(powers) if solution[offset+j]})
            b=relatives[color]*numerator/poles[axis]
            # Keep these separate before clearing; do not make an expanded
            # rational target then lose its circuit provenance.
            if b:terms.extend([-diagonal[axis]*shift(b,axis),b])
            flux+=b
        fluxes.append(flux)
    if 'coefficients' in c:coefficients=list(c['coefficients'])
    else:
        op,_=load_operator('8_11','A');coefficients=[F(0)]*(order+1)
        q=v**(-2);Q=N**(-2)
        for (b,j,e),z in op.items():coefficients[b]+=F(z)*q**e*Q**j
    terms=[a*f for a,f in zip(coefficients,relatives) if a]+terms
    print(json.dumps(dict(phase='rational_circuit_prepared',terms=len(terms),
                          seconds=time.perf_counter()-start)),flush=True)
    denominator=lcm([t.denominator() for t in terms])
    degree=list(map(int,denominator.degrees()))
    print(json.dumps(dict(phase='cleared_denominator',degrees=degree,
                          monomials=len(denominator.dict()),seconds=time.perf_counter()-start)),flush=True)
    total=S(0);counts=[]
    for i,t in enumerate(terms):
        p=t.numerator()*(denominator//t.denominator())
        total+=p;counts.append(len(p.dict()))
        if i%20==0:print(json.dumps(dict(phase='polynomial_replay',term=i,
                                       residual_terms=len(total.dict()),seconds=time.perf_counter()-start)),flush=True)
    verified=not total
    report=dict(source_candidate=str(args.candidate),
                source_candidate_sha256=hashlib.sha256(args.candidate.read_bytes()).hexdigest(),
                fixed_Ahat_sha256=rep['target_sha256'],prime=rep['prime'],parameters=rep['parameters'],
                formal_squared_edge_coordinates=['X1','X2','X3'],component=0,
                rational_summands=len(terms),cleared_denominator_degrees=degree,
                cleared_summand_monomial_counts=counts,exact_polynomial_identity_verified=verified,
                characteristic_zero_proved=False,global_flux_found=False,boundaries_certified=False,
                ann_all_proved=False,seconds=time.perf_counter()-start)
    stem=args.candidate.stem+'_polynomial_replay'
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    if not verified:raise ArithmeticError('exact modular polynomial replay failed')
    save(dict(fluxes=fluxes,diagonal_ratios=diagonal,terms=terms,denominator=denominator,
              coefficients=coefficients,report=report),str(OUT/(stem+'.sobj')))
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
