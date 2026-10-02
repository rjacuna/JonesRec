"""Exact formal-X3 fiber reduction of the stored scalar Ahat target.

The eight-state target comes from all fourteen exact source-derived
coefficient circuits. v,N are specialized, X3 remains formal throughout.
A zero scalar fiber is still not the full characteristic-zero16-state or
finite-support AnnAll certificate.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import time
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT
from pretty import load as load_operator


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--prime',type=int,default=1000003)
    ap.add_argument('--v',type=int,default=2);ap.add_argument('--N',type=int,default=3)
    args=ap.parse_args();start=time.perf_counter()
    data=load(str(OUT/'axis2_coefficient_circuit_colors14.sobj'))
    third=load(str(OUT/'axis3_connection_formal.sobj'))
    F=GF(args.prime);v=F(args.v);N=F(args.N);R=PolynomialRing(F,'X3');X=R.gen();L=R.fraction_field()
    def poly(p):return R(p.change_ring(F)(v,N,X))
    def spec(f):return L(poly(f.numerator()))/poly(f.denominator())
    values=[]
    for i,node in enumerate(data['nodes']):
        if node[0]=='rational_leaf':values.append(spec(node[1]))
        elif node[0]=='add':values.append(values[node[1]]+values[node[2]])
        else:values.append(values[node[1]]*values[node[2]])
    sources=[vector(L,[values[i] for i in c['remainder_nodes']]) for c in data['columns']]
    M=third['third_axis_connection'].apply_map(spec).change_ring(L)
    op,_=load_operator('8_11','A');order=max(b for b,j,e in op);q=v**(-2);Q=N**(-2)
    a=[F(0)]*(order+1);qp={e:q**e for b,j,e in op};Qp={j:Q**j for b,j,e in op}
    for (b,j,e),z in op.items():a[b]+=z*qp[e]*Qp[j]
    if not any(a):raise ArithmeticError('operator specialized to zero')
    # The orbit source columns contain f_r(X1)f_r(X2)f_r(X3).
    # Retain the removed scalar color gauge, which is part of the actual
    # h(n+r)/h(n) ratio and must multiply the original operator row.
    prefactors=[F(1)]
    for color in range(order):
        moved=N*v**color
        prefactors.append(prefactors[-1]*moved**(-4)*v**(-2)*
                          (v**2*moved**2-1)/(v**4*moved**2-1))
    target=sum((c*g*s for c,g,s in zip(a,prefactors,sources)),vector(L,8))
    t=target;b=vector(L,8);steps=[]
    def shift(f):return L(f.numerator()(v**2*X))/f.denominator()(v**2*X)
    def difference(b):return b.apply_map(shift)*M-b
    print(json.dumps(dict(phase='exact_scalar_target_prepared',dimension=8,
                          target_denominator_degrees=[int(f.denominator().degree()) for f in target],
                          seconds=time.perf_counter()-start)),flush=True)
    for j in range(order+1,2,-1):
        beta=1/(v**(2*j)*N**2);res=[]
        for f in t:
            if f.denominator()(beta):res.append(F(0));continue
            d,r=f.denominator().quo_rem(X-beta)
            if r or not d(beta):raise ArithmeticError('multiple third-axis moving pole')
            res.append(f.numerator()(beta)/d(beta))
        if not any(res):continue
        evaluated=M.apply_map(lambda f:f.numerator()(beta)/f.denominator()(beta)).change_ring(F)
        C=v**2*vector(F,res)*evaluated.inverse()
        piece=C.change_ring(L)*(L(1)/(X-v**2*beta)-1/(v**2*N**2-v**2*beta))
        t-=difference(piece);b+=piece
        if any(not f.denominator()(beta) for f in t):raise ArithmeticError('third-axis moving pole not removed')
        steps.append(dict(pole_orbit_index=j,coefficient_row=list(map(int,C))))
    if target!=difference(b)+t:raise ArithmeticError('exact third-axis target replay failed')
    p=1/(v**4*N**2);s=1/v**2;allowed=(X-p)*(X-s)**2
    if any(allowed.quo_rem(f.denominator())[1] for f in t):
        raise ArithmeticError('unrecorded third-axis remainder pole')
    report=dict(knot='8_11',component='scalar coordinate0 of original16-state tensor',
                quotient_dimension=8,prime=args.prime,parameters=dict(v=args.v,N=args.N),
                formal_coordinate='X3',stored_Ahat_order=order,operator_terms=len(op),
                target_sha256=hashlib.sha256((ROOT/'out/qholo/8_11_ahat.json').read_bytes()).hexdigest(),
                actual_scalar_color_prefactor_retained=True,
                exact_fiber_rational_identity_verified=True,moving_poles_removed=len(steps),
                fixed_scalar_target_remainder_zero=not any(t),
                nonzero_remainder_components=[i for i,f in enumerate(t) if f],
                remainder_denominator_degrees=[int(f.denominator().degree()) for f in t],
                characteristic_zero_proved=False,full16_state_flux_found=False,
                boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    stem=f'axis3_fixed_scalar_fiber_v{args.v}_N{args.N}_p{args.prime}'
    save(dict(field=L,target=target,connection=M,flux=b,remainder=t,steps=steps,
              source_color_remainders=sources,operator_coefficients=a,
              scalar_color_prefactors=prefactors,report=report),str(OUT/(stem+'.sobj')))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
