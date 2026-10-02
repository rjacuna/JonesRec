"""Exact coupled second-axis source reduction as a shared coefficient DAG.

v,N,X3 remain formal. Original source branches, moving-pole update
coefficients and normalized correction fluxes are retained. This is a
producer/reduction stage, not an AnnAll proof.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,GF,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT
from certificate_811_axis2_circuit import DAG

class RowDAG(DAG):
    def row_matrix(self,a,M):
        result=[]
        for j in range(M.ncols()):
            total=self.zero
            for i,x in enumerate(a):total=self.add(total,self.mul(x,self.leaf(M[i,j])))
            result.append(total)
        return result

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--colors',type=int,default=14)
    ap.add_argument('--compact-existing',action='store_true',help='retain full source proof artifact but save a search-only DAG')
    args=ap.parse_args();start=time.perf_counter()
    if args.compact_existing:
        filename=f'component2_second_coefficient_circuit_colors{args.colors}.sobj'
        full=load(str(OUT/filename))
        full['branch_source_proofs']=[{key:r[key] for key in ['color','branch','coordinate','weight_node','exact_source_replay']} for r in full['branch_source_proofs']]
        full['expanded_source_proof_artifact']=filename
        save(full,str(OUT/f'component2_second_coefficient_circuit_colors{args.colors}_compact.sobj'))
        print(json.dumps(dict(phase='compact_saved',full_source_proof_retained=filename,seconds=time.perf_counter()-start)),flush=True)
        return
    scalar=load(str(OUT/'axis2_coefficient_circuit_colors14.sobj'))
    cut=load(str(OUT/'component2_cut_quotient.sobj'))
    color=load(str(OUT/'component2_color_separable.sobj'))
    P=PolynomialRing(QQ,names=('v','N','X3'));K=P.fraction_field();v,N,Y=map(K,P.gens())
    HP=PolynomialRing(QQ,names=('v','N'));H=HP.fraction_field();vh,nh=map(H,HP.gens())
    R=PolynomialRing(H,'X2');X=R.gen();L=R.fraction_field()
    def coeff(f):return K(f.numerator()(v,N))/f.denominator()(v,N)
    def embed(f):return K(f.numerator()(v,N,Y))/f.denominator()(v,N,Y)
    def m_at(z):return cut['blocks'][0].apply_map(lambda f:K(f.numerator()(v,N,z,Y))/f.denominator()(v,N,z,Y)).change_ring(K)
    # Compute connection jets using X2 as a univariate formal variable,
    # while X3 remains in the exact coefficient field.
    Rk=PolynomialRing(K,'X2');Z=Rk.gen();Lk=Rk.fraction_field()
    M=cut['blocks'][0].apply_map(lambda f:Lk(f.numerator()(v,N,Z,Y))/f.denominator()(v,N,Z,Y)).change_ring(Lk)
    def at(f,z):return f.numerator()(z)/f.denominator()(z)
    def residue(f,z):
        if f.denominator()(z):return f.parent().ring().base_ring()(0)
        d,rem=f.denominator().quo_rem(f.parent().ring().gen()-z)
        if rem or not d(z):raise ArithmeticError('unexpected repeated pole')
        return f.numerator()(z)/d(z)
    def infinity(f):
        if f.numerator().degree()>f.denominator().degree():raise ArithmeticError('unexpected source infinity')
        return f.numerator().leading_coefficient()/f.denominator().leading_coefficient() if f.numerator().degree()==f.denominator().degree() else f.parent().ring().base_ring()(0)
    p=1/(v**4*N**2);s=1/v**2;x0=v**2*N**2
    Mi=M.apply_map(infinity).change_ring(K);Rp=M.apply_map(lambda f:residue(f,p)).change_ring(K)
    Rn=M.apply_map(lambda f:residue(f,N**2)).change_ring(K)
    S2=M.apply_map(lambda f:at(f*(Z-s)**2,s)).change_ring(K)
    S1=M.apply_map(lambda f:at((f*(Z-s)**2).derivative(),s)).change_ring(K)
    if M!=Mi.change_ring(Lk)+Rp.change_ring(Lk)/(Z-p)+Rn.change_ring(Lk)/(Z-N**2)+S1.change_ring(Lk)/(Z-s)+S2.change_ring(Lk)/(Z-s)**2:raise ArithmeticError('connection decomposition mismatch')
    dag=RowDAG(K);columns=[];branches=[];fr3=K(1)
    for r,proof in enumerate(scalar['initial_proofs'][:args.colors]):
        if r:fr3*=(v**(2*r)*N**2-Y)/(v**(2*r+2)*N**2*Y-1)
        neg={j:[dag.zero]*4 for j in range(2,r+2)};pos={j:[dag.zero]*4 for j in range(2,r+1)};rc=[dag.zero]*4
        def add_component(row,state,value):row[state]=dag.add(row[state],value)
        for j in range(2):
            f=proof['source'][j];constant=proof['constants'][j]
            weight=dag.leaf(fr3)
            add_component(rc,j,dag.mul(weight,dag.leaf(coeff(constant))))
            for index,res in proof['residues'].items():add_component(neg[index],j,dag.mul(weight,dag.leaf(coeff(res[j]))))
            for ell in range(r):
                gp=color['diagonal_one_index_products'][ell]
                # Reuse h_r's exactly verified partial fractions. Evaluate
                # at new positive poles without multiplying full h_r*g_l.
                gp=L(R(gp.numerator().list()))/R(gp.denominator().list())
                vertical=K(gp.numerator()(Y))/gp.denominator()(Y)
                branch_weight=dag.mul(dag.leaf(fr3),dag.mul(dag.leaf(coeff(color['prefactors'][ell])),dag.leaf(vertical)))
                branch_constant=constant*infinity(gp)
                add_component(rc,j+2,dag.mul(branch_weight,dag.leaf(coeff(branch_constant))))
                branch_neg={}
                for index,res in proof['residues'].items():
                    z=1/(vh**(2*index)*nh**2);c=res[j]*at(gp,z);branch_neg[index]=c
                    add_component(neg[index],j+2,dag.mul(branch_weight,dag.leaf(coeff(c))))
                branch_pos={}
                for index in range(2,ell+2):
                    z=vh**(2*index)*nh**2
                    c=at(f,z)*residue(gp,z);branch_pos[index]=c
                    add_component(pos[index],j+2,dag.mul(branch_weight,dag.leaf(coeff(c))))
                # Independent exact cleared source check in QQ(v,N)(X2).
                branch_source=f*gp
                rebuilt=L(branch_constant)
                for index,c in branch_neg.items():rebuilt+=c/(X-1/(vh**(2*index)*nh**2))
                for index,c in branch_pos.items():rebuilt+=c/(X-vh**(2*index)*nh**2)
                if rebuilt!=branch_source:raise ArithmeticError('branch source partialfraction mismatch')
                branches.append(dict(color=r,branch=ell,coordinate=j+2,source=branch_source,constant=branch_constant,negative=branch_neg,positive=branch_pos,weight_node=branch_weight,exact_source_replay=True))
        initial=dict(negative={j:list(row) for j,row in neg.items()},positive={j:list(row) for j,row in pos.items()},constant=list(rc))
        rb=list(neg.get(2,[dag.zero]*4));rs1=[dag.zero]*4;rs2=[dag.zero]*4;pieces=[]
        def updates(C,alpha):
            nonlocal rc,rb,rs1,rs2
            hp=1/(v**2*p-alpha)-1/(x0-alpha);hs=1/(v**2*s-alpha)-1/(x0-alpha)
            rb=dag.row_sub(rb,dag.row_scale(dag.row_matrix(C,Rp),hp))
            rs1=dag.row_sub(rs1,dag.row_sub(dag.row_scale(dag.row_matrix(C,S1),hs),dag.row_scale(dag.row_matrix(C,S2),v**2/(v**2*s-alpha)**2)))
            rs2=dag.row_sub(rs2,dag.row_scale(dag.row_matrix(C,S2),hs))
            rc=dag.row_sub(rc,dag.row_scale(dag.row_matrix(C,matrix.identity(K,4)-Mi),1/(x0-alpha)))
        for index in range(r+1,2,-1):
            beta=1/(v**(2*index)*N**2);evaluated=m_at(beta);inverse=evaluated.inverse()
            if evaluated*inverse!=matrix.identity(K,4):raise ArithmeticError('moving negative inverse replay failed')
            C=dag.row_scale(dag.row_matrix(neg[index],inverse),v**2)
            if index==3:rb=dag.row_add(rb,C)
            else:neg[index-1]=dag.row_add(neg[index-1],C)
            alpha=v**2*beta;updates(C,alpha);pieces.append(dict(kind='negative',orbit_index=index,flux_pole=alpha,C_nodes=C))
        for index in range(r,1,-1):
            alpha=v**(2*index)*N**2;beta=alpha/v**2;C=[dag.neg(i) for i in pos[index]]
            created=dag.row_scale(dag.row_matrix(C,m_at(beta)),1/v**2)
            if index!=2:pos[index-1]=dag.row_sub(pos[index-1],created)
            # At index2 m_at(beta) top rows are exactly zero; scalar
            # source has no positive poles, thus no created upper pole.
            elif any(m_at(beta)[i,j] for i in range(2,4) for j in range(4)):raise ArithmeticError('positive created boundary residue is not zero')
            updates(C,alpha);pieces.append(dict(kind='positive',orbit_index=index,flux_pole=alpha,C_nodes=C))
        roots=[row[state+j] for state in [0,2] for row in [rc,rb,rs1,rs2] for j in range(2)]+[dag.zero,dag.zero]
        columns.append(dict(color=r,remainder_nodes=roots,initial=initial,flux_pieces=pieces,source_factor=fr3))
        report=dict(colors_completed=len(columns),nodes=len(dag.nodes),exact_source_branch_checks=len(branches),formal_parameters=['v','N','X3'],connection_decomposition_replayed=True,fixed_Ahat_zero_checked=False,full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
        print(json.dumps(report),flush=True)
        save(dict(field=K,nodes=dag.nodes,columns=columns,branch_source_proofs=branches,connection=M,matrix_decomposition=[Mi,Rp,Rn,S1,S2],report=report),str(OUT/f'component2_second_coefficient_circuit_colors{args.colors}_partial.sobj'))
    save(dict(field=K,nodes=dag.nodes,columns=columns,branch_source_proofs=branches,connection=M,matrix_decomposition=[Mi,Rp,Rn,S1,S2],report=report),str(OUT/f'component2_second_coefficient_circuit_colors{args.colors}.sobj'))
    (OUT/f'component2_second_coefficient_circuit_colors{args.colors}.json').write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':main()
