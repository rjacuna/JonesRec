"""Fixed actual integrated44 source target: second-axis moving-pole reduction.

Keeps the birth{1}4 source coordinates and all lower/upper finite-sum faces.
A partial reduction is not a zero/nonexistence certificate. Exact symbolic
GF(p)(X3)(X2) replay and original guard/projection provenance are preserved.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,PolynomialRing,load,save,matrix,vector,DiGraph
from certificate_811_local import OUT

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--suffix',default='');args=ap.parse_args();name='actual_integrated44_second_moving'+args.suffix
    start=time.perf_counter();source=load(str(OUT/'actual_integrated_affine56_constraint.sobj'));target=load(str(OUT/('actual_integrated52_target_symbolic_modular'+args.suffix+'.sobj')));keep=list(range(40))+list(range(48,52));F=GF(target['report']['prime']);v=F(target['report']['v']);N=F(target['report']['N']);P=PolynomialRing(F,'X3');K=P.fraction_field();Z=K(P.gen());R=PolynomialRing(K,'X2');Y=R.gen();L=R.fraction_field();dim=44;x0=v**2*N**2
    def formal(f):
        def pol(p):return R({c:sum((F(co)*v**a*N**b*Z**d for (a,b,c1,d),co in p.dict().items() if c1==c),K(0)) for c in {e[2] for e in p.dict()}})
        return L(pol(f.numerator()))/pol(f.denominator())
    def fiber_pol(p):return R({c:sum((F(co)*Z**d for (c1,d),co in p.dict().items() if c1==c),K(0)) for c in {e[0] for e in p.dict()}})
    M=source['reduced_transports'][1].matrix_from_rows_and_columns(keep,keep).apply_map(formal).change_ring(L);D=fiber_pol(target['target_denominator']);original=vector(L,[L(fiber_pol(target['target_numerator'][i]))/D for i in keep]);t=vector(L,original);flux=vector(L,dim);pieces=[];freedoms=[]
    def at(f,a):
        if not f.denominator()(a):raise ArithmeticError('original second-axis rational evaluation guard failed')
        return K(f.numerator()(a))/f.denominator()(a)
    def shift(f):return L(f.numerator()(v**2*Y))/f.denominator()(v**2*Y)
    def delta(b):return b.apply_map(shift)*M-b
    def pole(f,a):
        D=f.denominator();m=0
        while not D(a):
            D,rem=D.quo_rem(Y-a)
            if rem:raise ArithmeticError('pole extraction quotient failed')
            m+=1
        return m,K(f.numerator()(a)/D(a)) if m else K(0)
    graph=DiGraph([list(range(dim)),[(i,j) for i in range(dim) for j in range(dim) if M[i,j]]],format='vertices_and_edges',loops=True);components=graph.strongly_connected_components();which={i:j for j,c in enumerate(components) for i in c};dag=DiGraph([list(range(len(components))),list({(which[i],which[j]) for i,j in graph.edges(labels=False) if which[i]!=which[j]})],format='vertices_and_edges');order=[sorted(components[j]) for j in dag.topological_sort()];inverse_cache={}
    def solve(rhs,a):
        if a not in inverse_cache:
            A=M.apply_map(lambda f:at(f,a)).change_ring(K)
            try:
                invs=[A.matrix_from_rows_and_columns(c,c).inverse() for c in order];inverse_cache[a]=(A,invs,None)
            except ZeroDivisionError:inverse_cache[a]=(A,None,A.left_kernel().basis_matrix())
        A,invs,null=inverse_cache[a]
        if invs is None:
            C=A.transpose().solve_right(rhs);return C,null
        out=vector(K,dim);done=[]
        for block,inv in zip(order,invs):
            rhsblock=vector(K,[rhs[j]-sum((out[i]*A[i,j] for i in done),K(0)) for j in block]);row=rhsblock*inv
            for i,c in zip(block,row):out[i]=c
            done+=block
        if out*A!=rhs:raise ArithmeticError('actual44 coupled residue solve replay fails')
        return out,matrix(K,0,dim)
    print(json.dumps(dict(phase='actual_integrated44_target_source_loaded',max_scc_size=max(map(len,order)),seconds=time.perf_counter()-start)),flush=True)
    for kind in ['negative','positive']:
        for j in range(14,2 if kind=='negative' else 1,-1):
            a=1/(v**(2*j)*N**2) if kind=='negative' else v**(2*j)*N**2
            while any(not f.denominator()(a) for f in t):
                local=[pole(f,a) for f in t];m=max(x[0] for x in local);lead=vector(K,[x[1] if x[0]==m else 0 for x in local])
                if kind=='negative':C,null=solve(v**(2*m)*lead,a);alpha=v**2*a
                else:C=-lead;null=matrix(K,0,dim);alpha=a
                if null.nrows():freedoms.append(dict(kind=kind,pole_index=j,multiplicity=m,basis=null,flux_pole=alpha))
                piece=C.change_ring(L)*(L(1)/(Y-alpha)**m-1/(x0-alpha)**m);difference=delta(piece);t-=difference;flux+=piece
                if max(pole(f,a)[0] for f in t)>=m:raise ArithmeticError('coupled44 moving pole not eliminated')
                pieces.append(dict(kind=kind,pole_index=j,multiplicity=m,coefficient=C,flux_pole=alpha,source_pole=a));save(dict(connection=M,original_target=original,flux=flux,remainder=t,pieces=pieces,homogeneous_freedoms=freedoms,partial=True),str(OUT/(name+'_prefix.sobj')));print(json.dumps(dict(phase='actual_integrated44_second_moving_pole',kind=kind,index=j,multiplicity=m,homogeneous_dimension=null.nrows(),seconds=time.perf_counter()-start)),flush=True)
    if original!=delta(flux)+t:raise ArithmeticError('exact actual integrated44 fixed-target rational replay failed')
    profiles=[dict(coordinate=i,numerator_degree=int(f.numerator().degree()),denominator_degree=int(f.denominator().degree()),factors=[dict(coefficients=list(map(str,p.list())),multiplicity=int(m)) for p,m in f.denominator().factor()]) for i,f in enumerate(t) if f];report=dict(status='actual_integrated44_fixed_target_second_partial_reduction',actual_birth1_source_carried=True,actual_first_integrated_volume_coordinates=40,actual_birth_coordinates=4,source_state_dimension=44,moving_pieces=len(pieces),max_scc_size=max(map(len,order)),exact_original_rational_target_replay=True,homogeneous_freedoms_retained=True,residual_nonzero_coordinates=[i for i,f in enumerate(t) if f],residual_profiles=profiles,finite_field_symbolic_variables=['X2','X3'],prime=int(F.characteristic()),v=int(v),N=int(N),characteristic_zero=False,residual_zero_self_base_infinity_solver_open=True,actual_second_lower_upper_and_created_strata_retained=True,finite_sum_boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start);save(dict(connection=M,original_target=original,flux=flux,remainder=t,pieces=pieces,homogeneous_freedoms=freedoms,report=report),str(OUT/(name+'.sobj')));(OUT/(name+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:value for k,value in report.items() if k!='residual_profiles'}),flush=True)
if __name__=='__main__':main()
