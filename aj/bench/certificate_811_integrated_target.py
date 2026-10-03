"""Fixed raw Ahat pullback in actual integrated52 source, formal X2/X3.

Uses per-step common polynomial denominators instead of repeated expanded
rational normalization. Remaining summations/faces are NOT removed. Exact
finite-field symbolic target rows are diagnostics pending char0/kernel replay.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,PolynomialRing,load,save,matrix,vector,lcm
from certificate_811_local import OUT

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--prime',type=int,default=1000003);ap.add_argument('--v',type=int,default=2);ap.add_argument('--N',type=int,default=3);ap.add_argument('--suffix',default='');args=ap.parse_args();name='actual_integrated52_target_symbolic_modular'+args.suffix
    start=time.perf_counter();source=load(str(OUT/'actual_integrated_affine56_constraint.sobj'));C=source['reduced_transports'][3];K=C.base_ring();F=GF(args.prime);v=F(args.v);N=F(args.N);P=PolynomialRing(F,names=('X2','X3'));Y,Z=P.gens();L=P.fraction_field();q=v**(-2);Q=N**(-2);raw=json.loads((ROOT/'out/qholo/8_11_ahat.json').read_text())['coefficients'];weights=[F(0)]*14;qe={e:q**e for b,j,e,c in raw};Qj={j:Q**j for b,j,e,c in raw}
    for b,j,e,c in raw:weights[b]+=F(c)*qe[e]*Qj[j]
    def embed(f,s):
        def pol(p):
            out=P(0)
            for (a,b,c,d),co in p.dict().items():out+=F(co)*v**(a+s*b)*N**b*Y**c*Z**d
            return out
        return L(pol(f.numerator()))/pol(f.denominator())
    steps=[];prefix_den=P(1);denominators=[prefix_den]
    for s in range(13):
        A=C.apply_map(lambda f:embed(f,s)).change_ring(L);D=lcm([f.denominator() for f in A.list()]);B=A.apply_map(lambda f:P(f*D)).change_ring(P)
        if B.change_ring(L)!=A*D:raise ArithmeticError('source color common-denominator quotient replay failed')
        steps.append(dict(matrix=A,polynomial_matrix=B,denominator=D,original_guards=[f.denominator() for f in A.list() if f]));prefix_den*=D;denominators.append(prefix_den);print(json.dumps(dict(phase='integrated52_color_commonD',offset=s,degree=[int(D.degree(x)) for x in P.gens()],monomials=len(D.dict()),seconds=time.perf_counter()-start)),flush=True)
    readout=vector(P,52);readout[0]=1;rows=[];H=vector(P,52);common=denominators[-1]
    for r in range(14):
        row=vector(P,readout)
        for s in range(r-1,-1,-1):row=row*steps[s]['polynomial_matrix']
        quotient,remainder=common.quo_rem(denominators[r])
        if remainder:raise ArithmeticError('target denominator provenance quotient failed')
        H+=weights[r]*quotient*row;rows.append(row);save(dict(steps=steps,source_rows=rows,target_partial=H,target_common_denominator=common,raw_weights=weights,completed_colors=r+1,partial=r<13),str(OUT/(name+'_prefix.sobj')));print(json.dumps(dict(phase='integrated52_raw_target_color',offset=r,numerator_monomials=sum(len(f.dict()) for f in row),maximum_degree=[max([0]+[int(f.degree(x)) for f in row if f]) for x in P.gens()],seconds=time.perf_counter()-start)),flush=True)
    comparisons=0
    for y,z in [(F(5),F(7)),(F(11),F(19)),(F(23),F(29))]:
        if not common(y,z):raise ArithmeticError('independent target comparison point is singular')
        independent=vector(F,52)
        for r in range(14):
            row=vector(F,52);row[0]=1
            for s in range(r-1,-1,-1):
                A=steps[s]['matrix'].apply_map(lambda f:F(f.numerator()(y,z))/f.denominator()(y,z)).change_ring(F);row=row*A
            independent+=weights[r]*row
        if independent!=vector(F,[f(y,z)/common(y,z) for f in H]):raise ArithmeticError('independent reverse actual color product target mismatch')
        comparisons+=1
    report=dict(status='fixed_raw_integrated52_symbolic_modular_target_retained',formal_remaining_variables=['X2','X3'],prime=args.prime,v=args.v,N=args.N,raw_operator_rows=len(raw),raw_content_division_used=False,source_state_dimension=52,colors=14,correct_reverse_order=True,per_step_commonD_original_fraction_replay=True,target_denominator_degree=[int(common.degree(x)) for x in P.gens()],target_numerator_degree=[max([0]+[int(f.degree(x)) for f in H if f]) for x in P.gens()],target_numerator_total_monomials=sum(len(f.dict()) for f in H),target_nonzero_coordinates=[i for i,f in enumerate(H) if f],independent_reverse_matrix_product_comparisons=comparisons,actual_second_third_summations_faces_unresolved=True,characteristic_zero=False,kernel_source_bindings_complete=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(steps=steps,source_rows=rows,target_numerator=H,target_denominator=common,raw_weights=weights,report=report),str(OUT/(name+'.sobj')));(OUT/(name+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':main()
