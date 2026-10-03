"""Literal integer circuit budgets for fixed actual integrated52 target.

Clears original color matrix fractions once with exact commonD. Matrix
products and raw Ahat remain unexpanded; degree and L1-mass bounds propagate
coordinatewise with explicit source polynomials and denominator guards.
"""
import argparse,hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import ZZ,load,save,lcm,matrix
from certificate_811_local import OUT

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--readout-reachable',action='store_true');args=ap.parse_args();start=time.perf_counter();source=load(str(OUT/'actual_integrated_affine56_constraint.sobj'));Cfull=source['reduced_transports'][3];keep=list(range(52));zero_witnesses=[]
    if args.readout_reachable:
        reachable={0}
        while True:
            expanded=reachable|{j for i in reachable for M in source['reduced_transports'].values() for j in range(52) if M[i,j]}
            if expanded==reachable:break
            reachable=expanded
        keep=sorted(reachable);zero_witnesses=[(d,i,j) for d,M in source['reduced_transports'].items() for i in keep for j in range(52) if j not in keep]
        if any(source['reduced_transports'][d][i,j] for d,i,j in zero_witnesses):raise ArithmeticError('actual-source readout invariant failed')
    C=Cfull.matrix_from_rows_and_columns(keep,keep);dim=len(keep);stem='actual_integrated'+str(dim)+'_target_integer_budget';K=C.base_ring();P=K.ring();v,N,Y,Z=P.gens();original=list(C.list());D=lcm([f.denominator() for f in original]);B=C.apply_map(lambda f:P(f*D)).change_ring(P);scale=lcm([c.denominator() for p in [D]+list(B.list()) for c in p.coefficients()]);D=P(D*scale);B=B*scale
    if B.change_ring(K)!=C*D or any(c.denominator()!=1 for p in [D]+list(B.list()) for c in p.coefficients()):raise ArithmeticError('source commonD integer fraction replay failed')
    def bound(p,offset=0):
        if not p:return None
        return dict(degree=[max(int(e[0])+offset*int(e[1]) for e in p.dict()),int(p.degree(N)),int(p.degree(Y)),int(p.degree(Z))],mass=sum(abs(int(c)) for c in p.coefficients()))
    def multiply(a,b):
        if a is None or b is None:return None
        return dict(degree=[x+y for x,y in zip(a['degree'],b['degree'])],mass=a['mass']*b['mass'])
    def add(a,b):
        if a is None:return b
        if b is None:return a
        return dict(degree=[max(x,y) for x,y in zip(a['degree'],b['degree'])],mass=a['mass']+b['mass'])
    bases=[[[bound(B[i,j],s) for j in range(dim)] for i in range(dim)] for s in range(13)];Ds=[bound(D,s) for s in range(13)];suffix=[None]*14;suffix[13]=dict(degree=[0,0,0,0],mass=1)
    for s in range(12,-1,-1):suffix[s]=multiply(Ds[s],suffix[s+1])
    rawpath=ROOT/'out/qholo/8_11_ahat.json';raw=json.loads(rawpath.read_text())['coefficients'];emax=max(e for r,j,e,c in raw);jmax=max(j for r,j,e,c in raw);operator=[]
    for r in range(14):
        terms=[(j,e,c) for b,j,e,c in raw if b==r];operator.append(dict(degree=[max(2*(emax-e) for j,e,c in terms),max(2*(jmax-j) for j,e,c in terms),0,0],mass=sum(abs(c) for j,e,c in terms)))
    target=[None]*dim;rowbounds=[]
    for r in range(14):
        row=[None]*dim;row[0]=dict(degree=[0,0,0,0],mass=1)
        for s in range(r-1,-1,-1):
            updated=[None]*dim
            for k,a in enumerate(row):
                if a is None:continue
                for j,b in enumerate(bases[s][k]):updated[j]=add(updated[j],multiply(a,b))
            row=updated
        rowbounds.append(row)
        for j,a in enumerate(row):target[j]=add(target[j],multiply(multiply(operator[r],suffix[r]),a))
    def compact(a):return None if a is None else dict(degree=a['degree'],L1_mass_bound=str(a['mass']),L1_mass_bits=a['mass'].bit_length())
    factorization=[dict(polynomial=str(f),multiplicity=int(m)) for f,m in D.factor()];report=dict(status='source_bound_integer_target_circuit_budgets',variables=['v','N','X2','X3'],source_matrix_dimension=dim,original_source_coordinates=keep,exact_invariant_outgoing_zero_count=len(zero_witnesses),source_commonD_degree=bound(D)['degree'],source_commonD_monomials=len(D.dict()),source_commonD_mass_bits=bound(D)['mass'].bit_length(),source_B_total_monomials=sum(len(p.dict()) for p in B.list()),commonD_joint_integer_scale=str(scale),commonD_original_fraction_crosscheck_characteristic_zero=True,original_fraction_guard_count=sum(bool(f) for f in original),target_degree_max=[max([0]+[a['degree'][i] for a in target if a]) for i in range(4)],target_mass_bits_max=max(a['mass'].bit_length() for a in target if a),target_coordinate_budgets=[compact(a) for a in target],target_lower8_coordinate_indices=list(range(40,48)),target_lower8_budgets=[compact(target[keep.index(j)]) if j in keep else None for j in range(40,48)],raw_operator_sha256=hashlib.sha256(rawpath.read_bytes()).hexdigest(),raw_integer_rows=len(raw),raw_common_laurent_clear_exponents=[2*emax,2*jmax],raw_common_laurent_monomial_guard='v and N nonzero',budget_for_entire_retained_matrix_circuit=True,target_polynomial_not_expanded=True,single_fiber_zero_not_lifted=True,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(source_original=C,source_original52=Cfull,source_keep=keep,exact_outgoing_zero_witnesses=zero_witnesses,integer_B=B,integer_D=D,joint_integer_scale=scale,original_denominator_guards=[f.denominator() for f in original if f],source_D_factorization=factorization,operator_coefficient_bounds=operator,ordered_row_bounds=rowbounds,target_coordinate_bounds=target,report=report),str(OUT/(stem+'.sobj')));(OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:value for k,value in report.items() if k not in ['target_coordinate_budgets','target_lower8_budgets']}),flush=True)
if __name__=='__main__':main()
