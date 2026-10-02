"""Fixed original0/4 third-axis search on the actual14-function quotient.

Both first/second source reductions retain exact correction fluxes.
Reuse the independently checked scalar8 solution, keep its cross forcing,
and solve the remaining6 rows over GF(p)(X3). Fibers are diagnostics;
characteristic-zero target and all finite-source faces remain open.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,PolynomialRing,load,save,matrix,vector,lcm
from certificate_811_local import OUT

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--radius',type=int,default=2);ap.add_argument('--power',type=int,default=2);ap.add_argument('--infinity-degree',type=int,default=0);args=ap.parse_args();start=time.perf_counter()
    second=load(str(OUT/'component4_second_coupled_fiber.sobj'));chart=load(str(OUT/'component4_third_chart_fiber.sobj'));old=load(str(OUT/'axis3_fixed_scalar_fiber_v2_N3_p1000003.sobj'));residual=load(str(OUT/'axis3_residual_radius2_power2.sobj'))
    F=GF(1000003);v=F(2);N=F(3);R=PolynomialRing(F,'X3');Z=R.gen();K=R.fraction_field()
    def embed(f):return K(R(f.numerator().list()))/R(f.denominator().list())
    M=chart['actual_invariant_connections'][0].apply_map(embed).change_ring(K);proj=chart['projector'].matrix_from_columns(chart['kept_indices']).matrix_from_columns(chart['actual_invariant_indices']).apply_map(embed).change_ring(K)
    weights=[a*N**(-4*r)*v**(-2*r*r)*(v**2*N**2-1)/(v**(2*r+2)*N**2-1) for r,a in enumerate(second['operator_coefficients'])]
    H=vector(K,14);projected_columns=[]
    for rec,w in zip(second['records'],weights):
        coeff=vector(K,[embed(f) for row in rec['coefficients'] for f in row]);column=coeff*proj;projected_columns.append(column);H+=w*column
    low=[0,1,2,3,6,7,10,11];top=[4,5,8,9,12,13];M0=M.matrix_from_rows_and_columns(low,low);T=M.matrix_from_rows_and_columns(top,top);cross=M.matrix_from_rows_and_columns(low,top)
    if any(M[i,j] for i in top for j in low):raise ArithmeticError('actual14 lower/top split not triangular')
    if M0!=old['connection'].apply_map(embed).change_ring(K):raise ArithmeticError('actual old scalar8 connection differs')
    H0=vector(K,[H[i] for i in low]);H1=vector(K,[H[i] for i in top]);B0=vector(K,[embed(f) for f in old['flux']+residual['flux']])
    def shift(f):return K(f.numerator()(v**2*Z))/f.denominator()(v**2*Z)
    if H0!=vector(K,[embed(f) for f in old['target']]) or B0.apply_map(shift)*M0-B0!=H0:raise ArithmeticError('independent oldscalar target/flux mismatch')
    forcing=H1-B0.apply_map(shift)*cross;t=vector(K,forcing);moving=vector(K,6);pieces=[];x0=v**2*N**2
    def at(f,a):return f.numerator()(a)/f.denominator()(a)
    def residue(f,a):
        if f.denominator()(a):return F(0)
        q,r=f.denominator().quo_rem(Z-a)
        if r or not q(a):raise ArithmeticError('source third moving pole not simple')
        return f.numerator()(a)/q(a)
    for j in range(14,2,-1):
        beta=1/(v**(2*j)*N**2);res=vector(F,[residue(f,beta) for f in t])
        if not any(res):continue
        C=v**2*res*T.apply_map(lambda f:at(f,beta)).change_ring(F).inverse();alpha=v**2*beta
        b=C.change_ring(K)*(K(1)/(Z-alpha)-1/(x0-alpha));t-=b.apply_map(shift)*T-b;moving+=b;pieces.append(dict(pole_orbit_index=j,coefficient=C))
        if any(not f.denominator()(beta) for f in t):raise ArithmeticError('third moving source pole not removed')
    if forcing!=moving.apply_map(shift)*T-moving+t:raise ArithmeticError('independent coupled third moving replay differs')
    print(json.dumps(dict(phase='actual0_4_third_moving_reduced',pieces=len(pieces),residual_denominators=[str(f.denominator().factor()) for f in t],seconds=time.perf_counter()-start)),flush=True)
    D=Z**args.power
    for j in range(-args.radius,args.radius+1):
        for a in [v**(2*j),v**(2*j)*N**2,v**(2*j)/N**2,v**(2*j)/F(2)]:D*=(Z-a)**args.power
    basis=[];columns=[]
    for state in range(6):
        for exponent in range(int(D.degree())+args.infinity_degree+1):
            b=vector(K,6);b[state]=K(Z**exponent)/D;basis.append(b);columns.append(b.apply_map(shift)*T-b)
    common=lcm([f.denominator() for row in columns+[t] for f in row]);polys=[[R(f*common) for f in row] for row in columns];rhs=[R(f*common) for f in t]
    degree=max([0]+[int(p.degree()) for row in polys+[rhs] for p in row if p]);A=matrix(F,[[row[state][e] for row in polys] for state in range(6) for e in range(degree+1)]);b=vector(F,[p[e] for p in rhs for e in range(degree+1)])
    rank=int(A.rank());aug=int(A.augment(matrix(F,len(b),1,list(b))).rank());report=dict(knot='8_11',original_tensor_coordinates=[0,4],actual_quotient_dimension=14,prime=1000003,v=2,N=3,formal_indices=['X3'],target_sha256=second['report']['target_sha256'],exact_scalar8_source_target_flux_matches=True,all_lower_to_original4_cross_forcing_retained=True,moving_poles=len(pieces),ansatz=dict(radius=args.radius,power=args.power,infinity_degree=args.infinity_degree,includes_half_orbit=True),matrix_shape=list(A.dimensions()),rank=rank,augmented_rank=aug,consistent=rank==aug,homogeneous_dimension=A.ncols()-rank,characteristic_zero_proved=False,full16_state_flux_found=False,boundaries_certified=False,generic_nonexistence_proved=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    payload=dict(report=report,projected_source_columns=projected_columns,target=H,connection=M,lower_indices=low,top_indices=top,lower_flux=B0,forcing=forcing,moving_flux=moving,remainder=t,pieces=pieces,residual_denominator=D)
    if rank==aug:
        solution=A.solve_right(b);B1=moving+sum((c*f for c,f in zip(solution,basis)),vector(K,6));flux=vector(K,14)
        for i,c in zip(low,B0):flux[i]=c
        for i,c in zip(top,B1):flux[i]=c
        if flux.apply_map(shift)*M-flux!=H:raise ArithmeticError('original0_4 fixed14 quotient rational replay failed')
        report['exact_original0_4_coupled14_quotient_fiber_replay']=True;report['upper_flux_status']=['nonzero' if at(f,x0) else 'zero' for f in B1];payload.update(flux=flux,top_flux=B1,solution=solution)
    stem=f'component4_fixed_radius{args.radius}_power{args.power}_infinity{args.infinity_degree}'
    save(payload,str(OUT/(stem+'.sobj')));(OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)

if __name__=='__main__':main()
