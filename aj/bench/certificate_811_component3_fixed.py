"""Exact formal-X3 fixed-Ahat search for original tensor coordinates0..3.

Lift the validated coupled0/2 chart through the actual last-leaf tensor
transport, retaining all forcing and original color source provenance.
This specialized symbolic modular search is not char0 or AnnAll.
"""
import argparse,hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,PolynomialRing,load,save,matrix,vector,lcm
from certificate_811_local import OUT

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--radius',type=int,default=2)
    ap.add_argument('--power',type=int,default=2);ap.add_argument('--infinity-degree',type=int,default=1)
    args=ap.parse_args();start=time.perf_counter()
    old=load(str(OUT/'component2_fixed_coupled_fiber.sobj'));leaf=load(str(OUT/'component3_leaf_split.sobj'));chart=load(str(OUT/'component2_corrected_chart.sobj'))
    F=GF(1000003);v=F(2);N=F(3);R=PolynomialRing(F,'X3');Y=R.gen();K=R.fraction_field()
    def spec(f,nn=N):
        def pol(p):
            terms={}
            for (a,b,c),z in p.dict().items():terms[c]=terms.get(c,F(0))+F(z)*v**a*nn**b
            return R(terms)
        return K(pol(f.numerator()))/pol(f.denominator())
    def color_spec(f,nn):
        def pol(p):
            terms={}
            for (a,b,c,d),z in p.dict().items():
                if c:raise ArithmeticError('leaf color still depends on X2')
                terms[d]=terms.get(d,F(0))+F(z)*v**a*nn**b
            return R(terms)
        return K(pol(f.numerator()))/pol(f.denominator())
    M0=leaf['base_connection'].apply_map(spec).change_ring(K);M1=leaf['top_connection'].apply_map(spec).change_ring(K)
    cross=leaf['cross_connection'].apply_map(spec).change_ring(K)
    projector=chart['projector'].matrix_from_columns(chart['kept_indices']).apply_map(spec).change_ring(K)
    if any(f.denominator().degree() or f.numerator().degree()>0 for f in projector.list()):raise ArithmeticError('corrected projector depends on X3')
    M2=old['second_axis_connection'];L=M2.base_ring();P=L.ring();X=P.gen();p=F(1)/(v**4*N**2);s=F(1)/v**2;x0=v**2*N**2
    def at(f,z):return f.numerator()(z)/f.denominator()(z)
    def residue(f,z):
        if f.denominator()(z):return F(0)
        d,rem=f.denominator().quo_rem(f.parent().ring().gen()-z)
        if rem or not d(z):raise ArithmeticError('unrecorded repeated residual pole')
        return f.numerator()(z)/d(z)
    def infinity(f):
        if f.numerator().degree()>f.denominator().degree():raise ArithmeticError('unbounded matrix infinity part')
        return f.numerator().leading_coefficient()/f.denominator().leading_coefficient() if f and f.numerator().degree()==f.denominator().degree() else f.parent().ring().base_ring()(0)
    Mi=M2.apply_map(infinity).change_ring(K);Rp=M2.apply_map(lambda f:residue(f,p)).change_ring(K)
    S2=M2.apply_map(lambda f:at(f*(X-s)**2,s)).change_ring(K)
    S1=M2.apply_map(lambda f:at((f*(X-s)**2).derivative(),s)).change_ring(K)
    columns=[]
    for r in range(14):
        neg={j:vector(K,4) for j in range(2,r+2)};pos={j:vector(K,4) for j in range(2,r+1)};rc=vector(K,4)
        for proof in old['source_proofs']:
            if proof['color']!=r:continue
            state=proof['source_coordinate'];weight=K(proof['weight']);rc[state]+=weight*F(proof['constants'])
            for (kind,j),c in proof['residues'].items():(neg if kind=='negative' else pos)[j][state]+=weight*F(c)
        rb=vector(K,neg.get(2,vector(K,4)));rs1=vector(K,4);rs2=vector(K,4)
        def updates(C,alpha):
            nonlocal rc,rb,rs1,rs2
            hp=1/(v**2*p-alpha)-1/(x0-alpha);hs=1/(v**2*s-alpha)-1/(x0-alpha)
            rb-=hp*C*Rp;rs1-=hs*C*S1-v**2/(v**2*s-alpha)**2*C*S2;rs2-=hs*C*S2
            rc-=C/(x0-alpha)*(matrix.identity(K,4)-Mi)
        for j in range(r+1,2,-1):
            beta=F(1)/(v**(2*j)*N**2);C=v**2*neg[j]*M2.apply_map(lambda f:at(f,beta)).change_ring(K).inverse()
            if j==3:rb+=C
            else:neg[j-1]+=C
            updates(C,v**2*beta)
        for j in range(r,1,-1):
            alpha=v**(2*j)*N**2;C=-pos[j]
            if j>2:pos[j-1]-=C/v**2*M2.apply_map(lambda f:at(f,alpha/v**2)).change_ring(K)
            updates(C,alpha)
        ambient=vector(K,[row[state+i] for state in [0,2] for row in [rc,rb,rs1,rs2] for i in range(2)]+[K(0),K(0)])
        columns.append(ambient*projector)
        print(json.dumps(dict(phase='original_coupled_source_column',color=r,seconds=time.perf_counter()-start)),flush=True)
    expected=vector(K,old['third_axis_target'])*projector
    if sum(columns,vector(K,16))!=expected:raise ArithmeticError('percolor original source differs from independent aggregate')
    B0=vector(K,old['third_axis_flux'])*projector
    def shift(f):return K(f.numerator()(v**2*Y))/f.denominator()(v**2*Y)
    def delta0(b):return b.apply_map(shift)*M0-b
    def delta1(b):return b.apply_map(shift)*M1-b
    if delta0(B0)!=expected:raise ArithmeticError('projected coupled source flux provenance failed')
    off=K(0);diag=K(1);offs=[]
    for r in range(14):
        offs.append(off)
        if r<13:off+=diag;color_diagonal=color_spec(leaf['leaf_color_diagonal'],N*v**r);diag*=color_diagonal
    target=sum((row*g for row,g in zip(columns,offs)),vector(K,16));forcing=target-B0.apply_map(shift)*cross
    t=vector(K,forcing);moving=vector(K,16);steps=[]
    for kind,indices in [('negative',range(14,2,-1)),('positive',range(13,1,-1))]:
        for j in indices:
            beta=F(1)/(v**(2*j)*N**2) if kind=='negative' else v**(2*j)*N**2
            res=vector(F,[F(residue(f,beta)) for f in t])
            if not any(res):continue
            if kind=='negative':C=v**2*res*M1.apply_map(lambda f:at(f,beta)).change_ring(F).inverse();alpha=v**2*beta
            else:C=-res;alpha=beta
            piece=C.change_ring(K)*(K(1)/(Y-alpha)-1/(x0-alpha));t-=delta1(piece);moving+=piece
            steps.append(dict(kind=kind,orbit_index=j,flux_pole=alpha,C=C))
    if forcing!=delta1(moving)+t:raise ArithmeticError('exact original coordinate3 moving-pole replay failed')
    print(json.dumps(dict(phase='original_coordinate3_moving_reduced',pieces=len(steps),residual_denominator_degrees=[int(f.denominator().degree()) for f in t],seconds=time.perf_counter()-start)),flush=True)
    D=Y**args.power
    for j in range(-args.radius,args.radius+1):
        for anchor in [F(1),N**2,F(1)/N**2]:D*=(Y-v**(2*j)*anchor)**args.power
    degree=int(D.degree())+args.infinity_degree;basis=[];differences=[]
    for coordinate in range(16):
        for exponent in range(degree+1):
            row=vector(K,16);row[coordinate]=K(Y**exponent)/D;basis.append(row);differences.append(delta1(row))
    common=lcm([f.denominator() for row in differences+[t] for f in row]);polys=[[R(f*common) for f in row] for row in differences];rhs=[R(f*common) for f in t]
    md=max([0]+[int(f.degree()) for row in polys+[rhs] for f in row if f])
    A=matrix(F,[[row[c][e] for row in polys] for c in range(16) for e in range(md+1)]);b=vector(F,[f[e] for f in rhs for e in range(md+1)])
    rank=int(A.rank());aug=int(A.augment(matrix(F,len(b),1,list(b))).rank())
    sha=hashlib.sha256((ROOT/'out/qholo/8_11_ahat.json').read_bytes()).hexdigest()
    if sha!=old['report']['target_sha256']:raise ArithmeticError('original stored Ahat digest changed')
    report=dict(knot='8_11',original_tensor_coordinates=[0,1,2,3],quotient_dimension=32,prime=1000003,parameters=dict(v=2,N=3),formal_indices=['X3'],target_sha256=sha,
        exact_original_210_source_proof_provenance_retained=True,exact_percolor_source_aggregate_replay=True,exact_projected_coupled_lower_flux_replay=True,all_cross_into_original_coordinate3_retained=True,
        moving_pieces=len(steps),residual_ansatz=dict(radius=args.radius,power=args.power,infinity_degree=args.infinity_degree),matrix_shape=list(A.dimensions()),rank=rank,augmented_rank=aug,consistent=rank==aug,homogeneous_dimension=A.ncols()-rank,
        characteristic_zero_proved=False,full16_state_flux_found=False,original_coordinate3_upper_face_may_survive=True,boundaries_certified=False,generic_nonexistence_proved=False,ann_all_proved=False)
    payload=dict(report=report,original_color_columns=columns,original_color_leaf_readout=offs,base_connection=M0,top_connection=M1,cross_connection=cross,base_flux=B0,target=target,forcing=forcing,moving_flux=moving,remainder=t,moving_pieces=steps,residual_denominator=D)
    if rank==aug:
        sol=A.solve_right(b);flux=sum((c*f for c,f in zip(sol,basis)),vector(K,16))
        if delta1(flux)!=t:raise ArithmeticError('coordinate3 residual rational replay failed')
        if delta1(moving+flux)+B0.apply_map(shift)*cross!=target:raise ArithmeticError('original coupled four-coordinate symbolic fiber replay failed')
        report['exact_original_coupled_four_coordinate_fiber_replay']=True
        report['upper_flux_status']=['pole' if not f.denominator()(x0) else ('zero' if not at(f,x0) else 'nonzero') for f in moving+flux]
        previous=load(str(OUT/'component1_quotient_radius2_power2_infinity1.sobj'))
        if list((moving+flux)[:8])!=list(previous['total_flux']):raise ArithmeticError('independent earlier originalcoordinate1 flux differs')
        report['independent_previous_original_coordinate1_flux_equal']=True
        linear=vector(F,[F(f.numerator().leading_coefficient()/f.denominator().leading_coefficient()) if f and f.numerator().degree()==f.denominator().degree()+1 else F(0) for f in flux])
        zero=vector(F,[F(residue(f,F(0))) for f in flux])
        if flux!=linear.change_ring(K)*(Y-x0)+zero.change_ring(K)*(K(1)/Y-1/x0):raise ArithmeticError('small generic linear/zero residual form fails')
        report['exact_small_linear_zero_residual_form_verified']=True
        payload.update(residual_flux=flux,total_flux=moving+flux,solution=sol,homogeneous_directions=A.right_kernel().basis())
        payload.update(linear_residual_coefficients=linear,zero_residual_coefficients=zero)
    else:report['exact_original_coupled_four_coordinate_fiber_replay']=False
    report['seconds']=time.perf_counter()-start
    stem=f'component3_fixed_leaf_radius{args.radius}_power{args.power}_infinity{args.infinity_degree}'
    save(payload,str(OUT/(stem+'.sobj')));(OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)

if __name__=='__main__':main()
