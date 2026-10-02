"""Exact symbolic source-to-second-quotient coefficient DAG for actual0/4.

v,N,X3 stay formal. Source profiles carry integer polynomials and exact
factor/local/degree checks. Every matrix inverse and local pole rewrite is
independently replayed. Fixed Ahat stays outside source columns.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,GF,PolynomialRing,load,save,matrix,vector,block_matrix
from certificate_811_local import OUT
from certificate_811_component2_circuit import RowDAG

def main():
    start=time.perf_counter();src=load(str(OUT/'component4_source_pole_profile_colors14.sobj'));chart=load(str(OUT/'component4_third_chart_formal.sobj'));fiber=load(str(OUT/'component4_second_coupled_fiber.sobj'))
    P=PolynomialRing(QQ,names=('v','N','X3'));K=P.fraction_field();v,N,Z=map(K,P.gens());R=PolynomialRing(K,'X2');Y=R.gen();L=R.fraction_field();p=1/(v**4*N**2);s=1/v**2;x0=v**2*N**2
    M=chart['second_connection'].change_ring(L)
    def at(f,a):return f.numerator()(a)/f.denominator()(a)
    def residue(f,a):
        if f.denominator()(a):return K(0)
        q,r=f.denominator().quo_rem(Y-a)
        if r or not q(a):raise ArithmeticError('source connection has unexpected repeated moving pole')
        return f.numerator()(a)/q(a)
    def inf(f):
        if f and f.numerator().degree()>f.denominator().degree():raise ArithmeticError('source matrix unbounded')
        return f.numerator().leading_coefficient()/f.denominator().leading_coefficient() if f and f.numerator().degree()==f.denominator().degree() else K(0)
    Mi=M.apply_map(inf).change_ring(K);Rp=M.apply_map(lambda f:residue(f,p)).change_ring(K);Rn=M.apply_map(lambda f:residue(f,N**2)).change_ring(K);S2=M.apply_map(lambda f:at(f*(Y-s)**2,s)).change_ring(K);S1=M.apply_map(lambda f:at((f*(Y-s)**2).derivative(),s)).change_ring(K)
    decomposition=Mi.change_ring(L)+Rp.change_ring(L)/(Y-p)+Rn.change_ring(L)/(Y-N**2)+S1.change_ring(L)/(Y-s)+S2.change_ring(L)/(Y-s)**2
    if M!=decomposition:raise ArithmeticError('actual five-state source connection decomposition differs')
    inverse={};universal=[];I=matrix.identity(K,5)
    def shift(f):return L(f.numerator()(v**2*Y))/f.denominator()(v**2*Y)
    for j in range(3,15):
        beta=1/(v**(2*j)*N**2);alpha=v**2*beta;A=M.apply_map(lambda f:at(f,beta)).change_ring(K);lower=A.submatrix(0,0,2,2);cross=A.submatrix(0,2,2,3);lam=A[2,2]
        if any(A[a,b]!=(lam if a==b else 0) for a in range(2,5) for b in range(2,5)) or any(A[a,b] for a in range(2,5) for b in range(2)):raise ArithmeticError('source cut inverse loses triangular scalar block')
        lowinv=lower.inverse();inv=block_matrix([[lowinv,-lowinv*cross/lam],[matrix(K,3,2),matrix.identity(K,3)/lam]])
        if A*inv!=I or inv*A!=I:raise ArithmeticError('generic source moving-pole inverse replay failed')
        inverse[j]=inv
        hs=1/(v**2*s-alpha)-1/(x0-alpha);hp=1/(v**2*p-alpha)-1/(x0-alpha)
        for i in range(5):
            C=vector(K,[int(a==i) for a in range(5)]);b=C.change_ring(L)*(L(1)/(Y-alpha)-1/(x0-alpha))
            rows=[C*(I-Mi)/(x0-alpha),C*hp*Rp,C*(hs*S1-v**2*S2/(v**2*s-alpha)**2),C*hs*S2]
            rhs=(C*A/v**2).change_ring(L)/(Y-beta)-C.change_ring(L)/(Y-alpha)+rows[0].change_ring(L)+rows[1].change_ring(L)/(Y-p)+rows[2].change_ring(L)/(Y-s)+rows[3].change_ring(L)/(Y-s)**2
            if b.apply_map(shift)*M-b!=rhs:raise ArithmeticError('actual universal second-pole rewrite differs')
            universal.append(dict(pole_orbit_index=j,row=i,exact_identity=True))
    print(json.dumps(dict(phase='exact_actual0_4_second_universal',inverse_replays=12,vector_identities=len(universal),seconds=time.perf_counter()-start)),flush=True)
    dag=RowDAG(K);zero=[dag.zero]*5
    def from_pair(pair):
        def pol(a):
            if any(e[2] for e in a):raise ArithmeticError('source pole coefficient retains second index')
            return P({(int(e[0]),int(e[1]),0):QQ(c) for e,c in a.items()})
        return K(pol(pair[0]))/pol(pair[1])
    proj=chart['projector'].matrix_from_columns(chart['kept_indices']).matrix_from_columns(chart['actual_invariant_indices']).change_ring(K)
    fr3=K(1);columns=[]
    for col in src['columns']:
        r=col['color']
        if r:fr3*=(v**(2*r)*N**2-Z)/(v**(2*r+2)*N**2*Z-1)
        gauge=dag.leaf(fr3);rc=[];neg={j:list(zero) for j in range(2,r+2)}
        for state,profile in enumerate(col['profiles']):
            rc.append(dag.mul(gauge,dag.leaf(from_pair(profile['constant']))))
            for j,res in profile['negative_residues'].items():neg[j][state]=dag.mul(gauge,dag.leaf(from_pair(res)))
        initial_constant=list(rc);initial_residues={j:list(a) for j,a in neg.items()};rb=list(neg.get(2,zero));rs1=list(zero);rs2=list(zero);pieces=[]
        for j in range(r+1,2,-1):
            alpha=1/(v**(2*j-2)*N**2);C=dag.row_scale(dag.row_matrix(neg[j],inverse[j]),v**2)
            if j==3:rb=dag.row_add(rb,C)
            else:neg[j-1]=dag.row_add(neg[j-1],C)
            hp=1/(v**2*p-alpha)-1/(x0-alpha);hs=1/(v**2*s-alpha)-1/(x0-alpha)
            rb=dag.row_sub(rb,dag.row_scale(dag.row_matrix(C,Rp),hp));rs1=dag.row_sub(rs1,dag.row_matrix(C,hs*S1-v**2*S2/(v**2*s-alpha)**2));rs2=dag.row_sub(rs2,dag.row_scale(dag.row_matrix(C,S2),hs));rc=dag.row_sub(rc,dag.row_matrix(C,(I-Mi)/(x0-alpha)))
            pieces.append(dict(pole_orbit_index=j,coefficient_nodes=C))
        ambient=rc+rb+rs1+rs2;reduced=dag.row_matrix(ambient,proj)
        columns.append(dict(color=r,remainder_nodes=reduced,ambient_remainder_nodes=ambient,moving_flux_pieces=pieces,initial_constant_nodes=initial_constant,initial_negative_residue_nodes=initial_residues,source_profile_artifact='component4_source_pole_profile_colors14.sobj'))
        print(json.dumps(dict(phase='actual0_4_second_source_DAG_column',color=r,nodes=len(dag.nodes),seconds=time.perf_counter()-start)),flush=True)
    # Independent symbolic finite-field parity, retainingX3 rather than
    # evaluating the summation/color variables to isolated numbers.
    FK=fiber['connection'].base_ring().ring().base_ring();FR=FK.ring();zz=FK(FR.gen());FF=FK.base_ring();vv=FF(2);nn=FF(3)
    def spec(f):
        def pol(a):return sum((FF(c)*vv**a0*nn**b0*zz**d0 for (a0,b0,d0),c in a.dict().items()),FK(0))
        return pol(f.numerator())/pol(f.denominator())
    vals=[]
    for node in dag.nodes:
        if node[0]=='rational_leaf':vals.append(spec(node[1]))
        elif node[0]=='add':vals.append(vals[node[1]]+vals[node[2]])
        else:vals.append(vals[node[1]]*vals[node[2]])
    pproj=proj.apply_map(spec).change_ring(FK);parity=0
    for col,rec in zip(columns,fiber['records']):
        expected=vector(FK,[z for row in rec['coefficients'] for z in row])*pproj
        actual=vector(FK,[vals[i] for i in col['remainder_nodes']])
        if actual!=expected:raise ArithmeticError('actual independent second-source rational-fiber DAG mismatch')
        parity+=14
    report=dict(knot='8_11',original_tensor_coordinates=[0,4],actual_quotient_dimension=14,formal_parameters=['v','N','X3'],colors=14,dag_nodes=len(dag.nodes),rational_leaves=sum(n[0]=='rational_leaf' for n in dag.nodes),exact_characteristic_zero_connection_decomposition=True,exact_two_sided_moving_inverse_replays=12,exact_universal_vector_pole_rewrites=len(universal),source_profile_structural_equations=src['report']['exact_local_residue_equations'],additional_independent_symbolic_GF_coefficient_parity=parity,fixed_Ahat_zero_checked=False,source_profile_kernel_checked=False,full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=K,nodes=dag.nodes,columns=columns,connection=M,projection=proj,moving_inverses=inverse,universal_pole_replays=universal,report=report),str(OUT/'component4_second_coefficient_circuit_colors14.sobj'));(OUT/'component4_second_coefficient_circuit_colors14.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)

if __name__=='__main__':main()
