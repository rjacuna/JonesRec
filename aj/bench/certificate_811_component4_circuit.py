"""Actual original0/4 third-axis characteristic-zero coefficient circuit.

Retain all14 quotient functions, full lower8-to-top6 forcing, moving
negative poles, the ghosthalf pole, and normalized first/second fluxes.
The lower8 scalar flux is a choice of linear preimage, not an annihilation
assumption. Its32 defects and all36 forced-top defects remain explicit.
"""
import argparse,json,sys,time,hashlib
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT
from certificate_811_axis2_circuit import DAG
from pretty import load as load_operator

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--colors',type=int,default=14)
    args=ap.parse_args();start=time.perf_counter()
    source=load(str(OUT/'component4_third_source_pole_profile_colors14.sobj'))
    chart=load(str(OUT/'component4_third_chart_formal.sobj'))
    law=load(str(OUT/'component4_residual_universal.sobj'))
    P=PolynomialRing(QQ,names=('v','N'));K=P.fraction_field();v,N=map(K,P.gens())
    R=PolynomialRing(K,'X3');Z=R.gen();L=R.fraction_field()
    def embed(f):
        def pol(p):return sum((K(c)*v**a*N**b*Z**d for (a,b,d),c in p.dict().items()),R(0))
        return L(pol(f.numerator()))/pol(f.denominator())
    def square_coefficient(f):
        def pol(p):return P({(2*int(a),2*int(b)):c for (a,b),c in p.dict().items()})
        return K(pol(f.numerator()))/pol(f.denominator())
    M=chart['actual_invariant_connections'][0].apply_map(embed).change_ring(L)
    low=[0,1,2,3,6,7,10,11];top=[4,5,8,9,12,13]
    if any(M[i,j] for i in top for j in low):raise ArithmeticError('actual14 source is not block triangular')
    x0=v**2*N**2;p=1/(v**4*N**2);s=1/v**2;h=K(1)/2
    def at(f,a):return f.numerator()(a)/f.denominator()(a)
    def shift(f):return L(f.numerator()(v**2*Z))/f.denominator()(v**2*Z)
    def residue(f,a):
        if f.denominator()(a):return K(0)
        q,r=f.denominator().quo_rem(Z-a)
        if r or not q(a):raise ArithmeticError('unrecorded multiple connection pole')
        return f.numerator()(a)/q(a)
    def inf(f):
        if f and f.numerator().degree()>f.denominator().degree():raise ArithmeticError('connection unbounded at infinity')
        return f.numerator().leading_coefficient()/f.denominator().leading_coefficient() if f and f.numerator().degree()==f.denominator().degree() else K(0)
    Ti=M.apply_map(inf).change_ring(K);Rp=M.apply_map(lambda f:residue(f,p)).change_ring(K)
    Rn=M.apply_map(lambda f:residue(f,N**2)).change_ring(K);Rh=M.apply_map(lambda f:residue(f,h)).change_ring(K)
    S2=M.apply_map(lambda f:at(f*(Z-s)**2,s)).change_ring(K)
    S1=M.apply_map(lambda f:at((f*(Z-s)**2).derivative(),s)).change_ring(K)
    if M!=Ti.change_ring(L)+Rp.change_ring(L)/(Z-p)+Rn.change_ring(L)/(Z-N**2)+Rh.change_ring(L)/(Z-h)+S1.change_ring(L)/(Z-s)+S2.change_ring(L)/(Z-s)**2:raise ArithmeticError('full14 connection partial fractions differ')
    I=matrix.identity(K,14)
    zero_maps=[(I-Ti)/x0,M.apply_map(lambda f:at(f,K(0))).change_ring(K)/v**2-I,
               Rp*(1/(v**2*p)-1/x0),S1*(1/(v**2*s)-1/x0)-S2/(v**2*s**2),
               S2*(1/(v**2*s)-1/x0),Rh*(1/(v**2*h)-1/x0)]
    zero_replays=0
    for i in low:
        b=vector(L,14);b[i]=L(1)/Z-1/x0
        coeff=[A.row(i).change_ring(L) for A in zero_maps]
        rebuilt=coeff[0]+coeff[1]/Z+coeff[2]/(Z-p)+coeff[3]/(Z-s)+coeff[4]/(Z-s)**2+coeff[5]/(Z-h)
        if b.apply_map(shift)*M-b!=rebuilt:raise ArithmeticError('lower8 full14 normalized zero flux differs')
        zero_replays+=14
    dag=DAG(K)
    def rowsum(xs):
        out=dag.zero
        for x in xs:out=dag.add(out,x)
        return out
    def row_matrix(row,A):return [rowsum([dag.mul(x,dag.leaf(A[i,j])) for i,x in enumerate(row)]) for j in range(A.ncols())]
    def beta(j):return 1/(v**(2*j)*N**2)
    inverses={};pole_replays=0
    for j in range(3,args.colors+1):
        evaluated=M.apply_map(lambda f:at(f,beta(j))).change_ring(K);inv=evaluated.inverse()
        if evaluated*inv!=I or inv*evaluated!=I:raise ArithmeticError('full14 moving inverse differs')
        inverses[j]=inv
        # Independent exact identity for each original row coefficient.
        alpha=v**2*beta(j);shape=L(1)/(Z-alpha)-1/(x0-alpha)
        a_p=1/(v**2*p-alpha)-1/(x0-alpha);a_s=1/(v**2*s-alpha)-1/(x0-alpha);a_h=1/(v**2*h-alpha)-1/(x0-alpha)
        predicted=[(I-Ti)/(x0-alpha),evaluated/v**2,Rp*a_p,S1*a_s-S2*v**2/(v**2*s-alpha)**2,S2*a_s,Rh*a_h]
        for i in range(14):
            b=vector(L,14);b[i]=shape
            cs=[A.row(i).change_ring(L) for A in predicted]
            # -B contributes its old pole at alpha; transport its new pole beta.
            old=vector(L,14);old[i]=-L(1)/(Z-alpha)
            rebuilt=cs[0]+cs[1]/(Z-beta(j))+cs[2]/(Z-p)+cs[3]/(Z-s)+cs[4]/(Z-s)**2+cs[5]/(Z-h)+old
            if b.apply_map(shift)*M-b!=rebuilt:raise ArithmeticError('full14 moving local flux identity differs')
            pole_replays+=14
    A=law['residual_map'];inv=law['residual_inverse'];selected=law['selected_output_coordinates']
    columns=[]
    for col in source['columns'][:args.colors]:
        r=col['color'];rc=[dag.leaf(square_coefficient(c)) for c in col['constant']]
        half=[dag.leaf(square_coefficient(c)) for c in col['half_residues']]
        moving={j:[dag.leaf(square_coefficient(c)) for c in row] for j,row in col['negative_residues'].items()}
        rb=list(moving.get(2,[dag.zero]*14));rs1=[dag.zero]*14;rs2=[dag.zero]*14;pieces=[]
        for j in range(r+1,2,-1):
            alpha=v**2*beta(j);C=dag.row_scale(row_matrix(moving[j],inverses[j]),v**2)
            if j==3:rb=dag.row_add(rb,C)
            else:moving[j-1]=dag.row_add(moving[j-1],C)
            a_p=1/(v**2*p-alpha)-1/(x0-alpha);a_s=1/(v**2*s-alpha)-1/(x0-alpha);a_h=1/(v**2*h-alpha)-1/(x0-alpha)
            rc=dag.row_sub(rc,dag.row_scale(row_matrix(C,I-Ti),1/(x0-alpha)))
            rb=dag.row_sub(rb,dag.row_scale(row_matrix(C,Rp),a_p))
            rs1=dag.row_sub(rs1,dag.row_add(dag.row_scale(row_matrix(C,S1),a_s),dag.row_scale(row_matrix(C,S2),-v**2/(v**2*s-alpha)**2)))
            rs2=dag.row_sub(rs2,dag.row_scale(row_matrix(C,S2),a_s))
            half=dag.row_sub(half,dag.row_scale(row_matrix(C,Rh),a_h))
            pieces.append(dict(pole_orbit_index=j,coefficient_nodes=C))
        C0=[dag.zero]*14
        for i in low:C0[i]=dag.mul(rc[i],dag.leaf(x0))
        remainder=[dag.row_sub(row,row_matrix(C0,B)) for row,B in zip([rc,[dag.zero]*14,rb,rs1,rs2,half],zero_maps)]
        desired=[remainder[g][i] for g in range(6) for i in top]
        parameters=row_matrix([desired[i] for i in selected],inv)
        top_defects=dag.row_sub(desired,row_matrix(parameters,A))
        lower_defects=[[remainder[g][i] for i in low] for g in [1,2,3,4]]
        # Include also lower constant/half obligations rather than relying
        # on a syntactic simplifier: complete original14 residual is audited.
        auxiliary=[[remainder[g][i] for i in low] for g in [0,5]]
        defects=lower_defects+[top_defects]+auxiliary
        columns.append(dict(color=r,moving_flux_pieces=pieces,lower_zero_flux_nodes=C0,
            residual_parameter_nodes=parameters,full_residual_nodes=remainder,defect_nodes=defects,
            source_profile_artifact='component4_third_source_pole_profile_colors14.sobj'))
        print(json.dumps(dict(phase='component4_third_column',color=r,nodes=len(dag.nodes),seconds=time.perf_counter()-start)),flush=True)
    op,_=load_operator('8_11','A');operator_nodes=[];weights=[]
    for color in range(args.colors):
        terms={(-2*e,-2*j):QQ(c) for (b,j,e),c in op.items() if b==color}
        mv=min(e[0] for e in terms);mn=min(e[1] for e in terms)
        operator_nodes.append(dag.leaf(K(P({(a-mv,b-mn):c for (a,b),c in terms.items()}))*v**mv*N**mn))
        gamma=N**(-4*color)*v**(-2*color**2)*(v**2*N**2-1)/(v**(2*color+2)*N**2-1)
        weights.append(dag.mul(operator_nodes[-1],dag.leaf(gamma)))
    fixed=[]
    for g in range(len(columns[0]['defect_nodes'])):
        row=[dag.zero]*len(columns[0]['defect_nodes'][g])
        for col in columns:row=dag.row_add(row,[dag.mul(x,weights[col['color']]) for x in col['defect_nodes'][g]])
        fixed.append(row)
    diagnostics=[]
    for vv,nn in [(2,3),(3,5),(5,7)]:
        values=dag.evaluate(1000003,[vv,nn]);nz=[(g,i) for g,row in enumerate(fixed) for i,x in enumerate(row) if values[x]]
        diagnostics.append(dict(v=vv,N=nn,prime=1000003,nonzero_defects=nz))
    report=dict(knot='8_11',original_tensor_coordinates=[0,4],actual_quotient_dimension=14,
        colors=args.colors,formal_parameters=['v','N'],dag_nodes=len(dag.nodes),rational_leaves=sum(x[0]=='rational_leaf' for x in dag.nodes),
        exact_full14_connection_decomposition=True,exact_lower8_full14_zero_identities=zero_replays,
        exact_full14_moving_pole_identities=pole_replays,exact_inverse_both_sides=len(inverses),
        residual_conditions=sum(map(len,fixed)),all_lower_to_top_forcing_retained=True,
        source_profile_artifact='component4_third_source_pole_profile_colors14.sobj',modular_diagnostics=diagnostics,
        target_sha256=hashlib.sha256((ROOT/'out/qholo/8_11_ahat.json').read_bytes()).hexdigest(),
        characteristic_zero_fixed_target_zeros_proved=False,full16_state_flux_found=False,
        boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    stem=f'component4_coefficient_circuit_colors{args.colors}'
    save(dict(field=K,nodes=dag.nodes,columns=columns,operator_nodes=operator_nodes,weight_nodes=weights,
        fixed_target_defect_nodes=fixed,connection_inverses=inverses,zero_maps=zero_maps,
        source_artifact='component4_third_source_pole_profile_colors14.sobj',universal_proof_artifact='component4_residual_universal.sobj',report=report),str(OUT/(stem+'.sobj')))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)

if __name__=='__main__':main()
