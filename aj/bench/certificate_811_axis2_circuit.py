"""Second-axis residue updates as a shared rational coefficient circuit.

Only initial source residues and the small connection matrices are
normalized. All subsequent residue propagation and flux coefficients
stay in a DAG, preserving the universal two-row identity's proof path.
"""
import argparse
import json
from pathlib import Path
import sys
import time
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,GF,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT


class DAG:
    def __init__(self,field):
        self.field=field;self.nodes=[];self.cache={};self.zero=self.leaf(field(0))
    def node(self,key):
        if key not in self.cache:self.cache[key]=len(self.nodes);self.nodes.append(key)
        return self.cache[key]
    def leaf(self,f):return self.node(('rational_leaf',self.field(f)))
    def add(self,a,b):
        if a==self.zero:return b
        if b==self.zero:return a
        return self.node(('add',min(a,b),max(a,b)))
    def mul(self,a,b):
        if a==self.zero or b==self.zero:return self.zero
        return self.node(('mul',min(a,b),max(a,b)))
    def neg(self,a):return self.mul(self.leaf(-1),a)
    def sub(self,a,b):return self.add(a,self.neg(b))
    def row_add(self,a,b):return [self.add(x,y) for x,y in zip(a,b)]
    def row_sub(self,a,b):return [self.sub(x,y) for x,y in zip(a,b)]
    def row_scale(self,a,c):return [self.mul(x,self.leaf(c)) for x in a]
    def row_matrix(self,a,M):
        return [self.add(self.mul(a[0],self.leaf(M[0,j])),self.mul(a[1],self.leaf(M[1,j])))
                for j in range(2)]
    def evaluate(self,prime,parameters):
        F=GF(prime);xs=list(map(F,parameters));values=[]
        for node in self.nodes:
            if node[0]=='rational_leaf':
                f=node[1];values.append(F(f.numerator().change_ring(F)(*xs))/
                                        f.denominator().change_ring(F)(*xs))
            elif node[0]=='add':values.append(values[node[1]]+values[node[2]])
            else:values.append(values[node[1]]*values[node[2]])
        return values


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--colors',type=int,default=14)
    ap.add_argument('--source-colors',type=int,default=14)
    args=ap.parse_args();start=time.perf_counter()
    src=load(str(OUT/f'axis1_source_reduction_formal_colors{args.source_colors}.sobj'))
    q=load(str(OUT/'axis1_quotient_formal.sobj'))
    validated=load(str(OUT/'axis2_sparse_colors4.sobj'))
    B=PolynomialRing(QQ,names=('v','N','X3'));K=B.fraction_field();v,N,X3=map(K,B.gens())
    P=PolynomialRing(QQ,names=('v','N'));H=P.fraction_field();vh,nh=map(H,P.gens())
    R=PolynomialRing(H,'X2');X=R.gen();L=R.fraction_field()
    def source_embed(f):return L(f.numerator()(vh,nh,X))/f.denominator()(vh,nh,X)
    def coeff_embed(f):return K(f.numerator()(v,N))/f.denominator()(v,N)
    def value(f,a):return f.numerator()(a)/f.denominator()(a)
    def residue(f,a):
        if f.denominator()(a):return H(0)
        divisor,rem=f.denominator().quo_rem(X-a)
        if rem or not divisor(a):raise ArithmeticError('initial source pole is not simple')
        return f.numerator()(a)/divisor(a)
    def infinity(f):
        if f.numerator().degree()>f.denominator().degree():raise ArithmeticError('initial source is unbounded')
        return f.numerator().leading_coefficient()/f.denominator().leading_coefficient() if\
            f.numerator().degree()==f.denominator().degree() else H(0)
    # The exact universal formula and decomposition have already been
    # independently checked over QQ(v,N,X3,beta). Re-embed its small
    # coefficients, discarding the unused beta variable.
    def small(f):return K(f.numerator()(v,N,X3,K(1)))/f.denominator()(v,N,X3,K(1))
    Mi,Rp,Rn,S1,S2=[M.apply_map(small).change_ring(K) for M in validated['matrix_decomposition']]
    def M_at(beta):
        return q['transports'][0].apply_map(lambda f:K(f.numerator()(v,N,beta,X3))/
                                           f.denominator()(v,N,beta,X3)).change_ring(K)
    dag=DAG(K);p=1/(v**4*N**2);s=1/v**2;x0=v**2*N**2;I=matrix.identity(K,2)
    fr=L(1);fr3=K(1);columns=[];initial_proofs=[]
    for color,record in enumerate(src['source_reductions'][:args.colors]):
        if color:
            fr*=L(vh**(2*color)*nh**2-X)/(vh**(2*color+2)*nh**2*X-1)
            fr3*=(v**(2*color)*N**2-X3)/(v**(2*color+2)*N**2*X3-1)
        source=[source_embed(c)*fr for c in record['remainder']]
        initial={j:[residue(f,1/(vh**(2*j)*nh**2)) for f in source]
                 for j in range(2,color+2)}
        constants=[infinity(f) for f in source]
        # Clear the initial source's univariate denominator explicitly;
        # no multivariate X3 normalization is needed for this exact check.
        for coordinate,(f,c) in enumerate(zip(source,constants)):
            total=f.numerator()-c*f.denominator()
            for j,res in initial.items():
                beta_h=1/(vh**(2*j)*nh**2)
                divisor,rem=f.denominator().quo_rem(X-beta_h)
                if rem:
                    if res[coordinate]:raise ArithmeticError('residue at a regular source point')
                    continue
                total-=res[coordinate]*divisor
            if total:raise ArithmeticError('initial source cleared polynomial check failed')
        initial_proofs.append(dict(color=color,source=source,residues=initial,constants=constants,
                                   exact_cleared_polynomial_identity=True))
        # Retain the source gauge as its own shared node. Normalizing
        # c(v,N)*f_r(X3) would expand the large three-variable leaf again.
        gauge=dag.leaf(fr3)
        moving={j:[dag.mul(dag.leaf(coeff_embed(c)),gauge) for c in row] for j,row in initial.items()}
        rc=[dag.mul(dag.leaf(coeff_embed(c)),gauge) for c in constants]
        rb=moving.get(2,[dag.zero]*2);rs1=[dag.zero]*2;rs2=[dag.zero]*2;pieces=[]
        for j in range(color+1,2,-1):
            beta_j=1/(v**(2*j)*N**2);alpha=v**2*beta_j
            C=dag.row_scale(dag.row_matrix(moving[j],M_at(beta_j).inverse()),v**2)
            if j==3:rb=dag.row_add(rb,C)
            else:moving[j-1]=dag.row_add(moving[j-1],C)
            base_scale=1/(v**2*p-alpha)-1/(x0-alpha)
            self_scale=1/(v**2*s-alpha)-1/(x0-alpha)
            rb=dag.row_sub(rb,dag.row_scale(dag.row_matrix(C,Rp),base_scale))
            rs2=dag.row_sub(rs2,dag.row_scale(dag.row_matrix(C,S2),self_scale))
            rs1=dag.row_sub(rs1,dag.row_add(dag.row_scale(dag.row_matrix(C,S1),self_scale),
                dag.row_scale(dag.row_matrix(C,S2),-v**2/(v**2*s-alpha)**2)))
            rc=dag.row_sub(rc,dag.row_scale(dag.row_matrix(C,I-Mi),1/(x0-alpha)))
            pieces.append(dict(pole_orbit_index=j,coefficient_nodes=C))
        columns.append(dict(color=color,flux_pieces=pieces,remainder_nodes=rc+rb+rs1+rs2,
                            source_factor=fr3))
        print(json.dumps(dict(phase='coefficient_circuit_column',color=color,nodes=len(dag.nodes),
                              seconds=time.perf_counter()-start)),flush=True)
        save(dict(field=K,nodes=dag.nodes,columns=columns,initial_proofs=initial_proofs,
                  universal_proof_artifact='axis2_sparse_colors4.sobj',complete=False,ann_all_proved=False),
             str(OUT/f'axis2_coefficient_circuit_colors{args.colors}_partial.sobj'))
    # Compare the circuit with four independently fully expanded exact
    # source reductions. These modular evaluations check implementation;
    # the circuit's algebraic derivation is the universal identity plus
    # the exact initial cleared polynomial checks above.
    checks=0
    for parameters in [(2,3,5),(3,5,7),(5,7,11)]:
        values=dag.evaluate(1000003,parameters);F=GF(1000003);vv,nn,xx=map(F,parameters)
        fr3v=F(1)
        for col,reference in zip(columns,validated['source_reductions']):
            color=col['color']
            if color:fr3v*=(vv**(2*color)*nn**2-xx)/(vv**(2*color+2)*nn**2*xx-1)
            expected=[]
            for row in reference['remainder_coefficients']:
                for f in row:
                    expected.append(fr3v*F(f.numerator().change_ring(F)(vv,nn,xx,F(1)))/
                                    f.denominator().change_ring(F)(vv,nn,xx,F(1)))
            if [values[i] for i in col['remainder_nodes']]!=expected:
                raise ArithmeticError('coefficient circuit disagrees with independent exact reduction')
            checks+=1
    report=dict(knot='8_11',scalar_component=0,colors=args.colors,formal_parameters=['v','N','X3'],
                dag_nodes=len(dag.nodes),normalized_rational_leaves=sum(n[0]=='rational_leaf' for n in dag.nodes),
                exact_initial_source_polynomial_checks=2*len(initial_proofs),
                universal_flux_proof_artifact='axis2_sparse_colors4.sobj',
                independent_expanded_reference_modular_checks=checks,
                all_initial_source_factors_retained=True,third_axis_reduction_complete=False,
                fixed_Ahat_remainder_zero_proved=False,boundaries_certified=False,ann_all_proved=False,
                seconds=time.perf_counter()-start)
    save(dict(field=K,nodes=dag.nodes,columns=columns,initial_proofs=initial_proofs,
              universal_proof_artifact='axis2_sparse_colors4.sobj',report=report),
         str(OUT/f'axis2_coefficient_circuit_colors{args.colors}.sobj'))
    (OUT/f'axis2_coefficient_circuit_colors{args.colors}.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
