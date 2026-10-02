"""Exact third-axis quotient lifting for actual state coordinate1.

Firsttwo directions match coordinate0; only the last leaf is top instead
of Z. Preserve the exact source-derived scalar flux and actual color/source
matrices. The result is an exact formal-X3 fiber, not characteristiczero or
full16 or a boundary certificate. A failed ansatz is not nonexistence.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save,matrix,vector,lcm
from certificate_811_local import OUT


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--radius',type=int,default=2)
    ap.add_argument('--power',type=int,default=2)
    ap.add_argument('--infinity-degree',type=int,default=1)
    args=ap.parse_args();start=time.perf_counter()
    scalar=load(str(OUT/'axis3_fixed_scalar_fiber_v2_N3_p1000003.sobj'))
    zero=load(str(OUT/'axis3_residual_radius2_power2.sobj'))
    network=load(str(OUT/'network_flat_state.sobj'))
    M0=scalar['connection'];L=M0.base_ring();R=L.ring();F=R.base_ring();X=R.gen();v=F(2);N=F(3)
    def spec(f,nn=N):
        def poly(p):
            out=R(0)
            for (ev,en,e1,e2,e3),c in p.dict().items():
                if e1 or e2 or e3%2:raise ArithmeticError('unexpected incident-coordinate dependence')
                out+=F(c)*v**ev*nn**en*X**(e3//2)
            return out
        return L(poly(f.numerator()))/poly(f.denominator())
    originalM=network['transports'][2]
    d11=spec(originalM[1,1]/originalM[0,0]);d01=spec(originalM[0,1]/originalM[0,0])
    x0=v**2*N**2;p=1/(v**4*N**2)
    if d11!=v**2*(X-x0)*(X-p):raise ArithmeticError('diagonal leaf factorization mismatch')
    if d01!=-v**8*N**4*X*(X-x0)/(v**6*N**4-1):raise ArithmeticError('cross leaf factorization mismatch')
    M1=d11*M0;cross=d01*M0
    B0=scalar['flux']+zero['flux']
    def shift(f):return L(f.numerator()(v**2*X))/f.denominator()(v**2*X)
    if B0.apply_map(shift)*M0-B0!=scalar['target']:raise ArithmeticError('scalar exact fiber provenance failed')
    Mcolor=network['transports'][3]
    if Mcolor[0,1]!=1:raise ArithmeticError('unexpected leaf color readout')
    off=L(0);diag=L(1);offs=[off]
    for r in range(13):
        off+=diag;diag*=spec(Mcolor[1,1],N*v**r);offs.append(off)
    t1=sum((aa*gg*off*source for aa,gg,off,source in zip(scalar['operator_coefficients'],
             scalar['scalar_color_prefactors'],offs,scalar['source_color_remainders'])),vector(L,8))
    forcing=t1-B0.apply_map(shift)*cross;t=forcing;movingflux=vector(L,8);steps=[]
    def difference(b):return b.apply_map(shift)*M1-b
    print(json.dumps(dict(phase='component1_exact_quotient_forcing',
      denominator_degrees=[int(f.denominator().degree()) for f in forcing],seconds=time.perf_counter()-start)),flush=True)
    for j in range(14,2,-1):
        beta=1/(v**(2*j)*N**2);res=[]
        for f in t:
            if f.denominator()(beta):res.append(F(0));continue
            d,rem=f.denominator().quo_rem(X-beta)
            if rem or not d(beta):raise ArithmeticError('multiple component1 moving pole')
            res.append(f.numerator()(beta)/d(beta))
        if not any(res):continue
        evaluated=M1.apply_map(lambda f:f.numerator()(beta)/f.denominator()(beta)).change_ring(F)
        C=v**2*vector(F,res)*evaluated.inverse()
        piece=C.change_ring(L)*(L(1)/(X-v**2*beta)-1/(x0-v**2*beta))
        t-=difference(piece);movingflux+=piece;steps.append(dict(pole_orbit_index=j,C=list(map(int,C))))
    positive_steps=[]
    # Color offdiagonals introduce positive-N poles. Shifted divergence
    # moves their unshifted flux poles down the orbit. The final created
    # pole X3=x0 is cancelled by the actual diagonal connection zero.
    for j in range(13,1,-1):
        beta=v**(2*j)*N**2;res=[]
        for f in t:
            if f.denominator()(beta):res.append(F(0));continue
            d,rem=f.denominator().quo_rem(X-beta)
            if rem or not d(beta):raise ArithmeticError('multiple component1 positive-N pole')
            res.append(f.numerator()(beta)/d(beta))
        if not any(res):continue
        C=-vector(F,res)
        piece=C.change_ring(L)*(L(1)/(X-beta)-1/(x0-beta))
        t-=difference(piece);movingflux+=piece
        positive_steps.append(dict(pole_orbit_index=j,C=list(map(int,C))))
    if forcing!=difference(movingflux)+t:raise ArithmeticError('component1 moving-pole exact replay failed')
    print(json.dumps(dict(phase='component1_quotient_moving_reduced',moving_poles=len(steps),positive_N_poles=len(positive_steps),
      remainder_denominator_degrees=[int(f.denominator().degree()) for f in t],seconds=time.perf_counter()-start)),flush=True)
    D=X**args.power
    for j in range(-args.radius,args.radius+1):
        for anchor in [F(1),N**2,1/N**2]:D*=(X-v**(2*j)*anchor)**args.power
    degree=int(D.degree())+args.infinity_degree;basis=[];columns=[]
    infinity=M1.apply_map(lambda f:f.numerator().leading_coefficient()/f.denominator().leading_coefficient()
      if f.numerator().degree()==f.denominator().degree() else F(0)).change_ring(F)
    if infinity!=matrix.identity(F,8)/v**2:raise ArithmeticError('unexpected component1 infinity resonance')
    for component in range(8):
        for exponent in range(degree+1):
            b=vector(L,8);b[component]=L(X**exponent)/D;basis.append(b);columns.append(difference(b))
    common=lcm([f.denominator() for row in columns+[t] for f in row]);polys=[[R(f*common) for f in row] for row in columns]
    rhs=[R(f*common) for f in t];md=max([0]+[int(p.degree()) for row in polys+[rhs] for p in row if p])
    A=matrix(F,[[row[component][exponent] for row in polys] for component in range(8) for exponent in range(md+1)])
    b=vector(F,[p[exponent] for p in rhs for exponent in range(md+1)])
    rank=int(A.rank());aug=int(A.augment(matrix(F,len(b),1,list(b))).rank())
    report=dict(knot='8_11',state_coordinates=[0,1],quotient_dimension=8,prime=1000003,parameters=dict(v=2,N=3),
      formal_coordinate='X3',original_target_sha256=scalar['report']['target_sha256'],
      source_diagonal_ratio='v²(X3−v²N²)(X3−1/(v⁴N²))',
      source_cross_ratio='−v⁸N⁴ X3(X3−v²N²)/(v⁶N⁴−1)',
      color_readout_entry01=1,source_index_directions1_2_unchanged=True,moving_poles_removed=len(steps),positive_N_poles_removed=len(positive_steps),
      residual_pole_radius=args.radius,residual_pole_power=args.power,flux_infinity_degree=args.infinity_degree,
      infinity_connection_eigenvalue='v^(-2)',matrix_shape=list(A.dimensions()),
      rank=rank,augmented_rank=aug,consistent=rank==aug,homogeneous_dimension=A.ncols()-rank,
      scalar_particular_choice='exact source-derived axis3 flux, zero-orbit completion',
      scalar_homogeneous_freedoms_varied=False,exact_fiber_moving_pole_replay=True,
      characteristic_zero_proved=False,source_to_quotient_induction_kernel_checked=False,
      generic_nonexistence_proved=False,full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False)
    payload=dict(report=report,target1=t1,forcing=forcing,scalar_flux=B0,connection=M1,cross_connection=cross,
                 moving_flux=movingflux,remainder=t,steps=steps,positive_steps=positive_steps,denominator=D,color_readout_offdiagonals=offs)
    if rank==aug:
        solution=A.solve_right(b);flux=sum((c*f for c,f in zip(solution,basis)),vector(L,8))
        if difference(flux)!=t:raise ArithmeticError('component1 residual exact rational replay failed')
        if difference(movingflux+flux)+B0.apply_map(shift)*cross!=t1:
            raise ArithmeticError('coupled quotient exact replay failed')
        payload.update(residual_flux=flux,total_flux=movingflux+flux,solution=solution,kernel=A.right_kernel().basis())
        report['exact_coupled_quotient_fiber_identity_verified']=True
    report['seconds']=time.perf_counter()-start
    stem=f'component1_quotient_radius{args.radius}_power{args.power}_infinity{args.infinity_degree}'
    save(payload,str(OUT/(stem+'.sobj')));(OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
