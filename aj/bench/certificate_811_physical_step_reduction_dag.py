"""Bounded original offset1 reduction DAG, one coordinate, no new pullback.

Retain original flux, output coefficients, source matrix, shapes and faces.
The resulting rational identity has no sequence zero/Ann premise. This is a
producer/bound audit; its source leaves and clearing witnesses still need Lean.
"""
import argparse,hashlib,json,sys,time,math
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811';sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import vector
from streaming_sage_pickle import load
from tensor174_rational_matrix_action import Tensor174RowAction
from certificate_811_axis2_circuit import DAG
from monic_fraction_units import normalize_fraction_units

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--coordinate',type=int,default=0);args=ap.parse_args();j=args.coordinate
    if not 0<=j<174:raise ValueError('coordinate0..173')
    destination=OUT/f'actual_physical_offset1_reduction_dag_coordinate{j}.json'
    if destination.exists():raise ValueError('preserve immutable DAG')
    start=time.perf_counter();cache=OUT/'actual_raw9_parameter_fiber_char0_v_N.sobj';rowpath=OUT/'actual_raw9_physical_pullback_char0_offset1.sobj'
    pins=[(cache,'e6388f57bb039611deee4ca910b02c173cc7c11f5bca3ad00da5ce51dc5d2930'),(rowpath,'f6d33c930374edc3c02e45a78c8b12c03221aa7b5d99c2b0dff289cc08430165')]
    for p,h in pins:
        if sha(p)!=h:raise ArithmeticError('immutable input changed')
    cached=load(str(cache));saved=load(str(rowpath));f=cached['fiber_fields'];K=f['K'];action=Tensor174RowAction(K,f['M']);binding=action.bind_source();G=action.G
    dag=DAG(G)
    def leaf(x):return dag.leaf(action.to_flat(K(x)))
    def total(xs):
        z=dag.zero
        for x in xs:z=dag.add(z,x)
        return z
    coeff=saved['row'][:1068];flux=saved['recipe']['original_third_flux174'];literal=saved['recipe']['original_new_third_row174'];q=f['q'];Z=f['Z']
    def shift(x):return K(x.numerator()(q*Z))/x.denominator()(q*Z)
    column=j//2
    even=total([dag.mul(leaf(shift(flux[2*i])),dag.leaf(c)) for (i,k),c in action.core.items() if k==column])
    if j%2:
        odd=total([dag.mul(leaf(shift(flux[2*i+1])),dag.leaf(c)) for (i,k),c in action.core.items() if k==column])
        raised=dag.add(dag.mul(dag.leaf(action.S),even),odd)
    else:raised=dag.mul(dag.leaf(action.R),even)
    weighted_terms=[dag.mul(leaf(coeff[174*k+j]),leaf(f['shapes'][k])) for k in range(5)]
    weighted_terms.append(dag.mul(leaf(coeff[870+j]),leaf(f['shapes'][6])))
    for offset,matrix,shape in [(1044,f['frame_old'],f['shapes'][5]),(1056,f['future_old'],f['shapes'][7])]:
        weighted_terms.extend(dag.mul(dag.mul(leaf(coeff[offset+i]),leaf(matrix[i,j])),leaf(shape)) for i in range(12))
    output=dag.sub(dag.add(dag.sub(leaf(literal[j]),raised),leaf(flux[j])),total(weighted_terms))
    # An independent scalar field replay, not a sequence assertion.
    evaluated=[]
    for n in dag.nodes:
        if n[0]=='rational_leaf':evaluated.append(n[1])
        elif n[0]=='add':evaluated.append(normalize_fraction_units(evaluated[n[1]]+evaluated[n[2]]))
        else:evaluated.append(normalize_fraction_units(evaluated[n[1]]*evaluated[n[2]]))
    if evaluated[output]:raise ArithmeticError('retained reduction identity fails exact replay')
    if not evaluated[output]+1:raise ArithmeticError('coordinate mutation escaped')
    portable=[];bounds=[]
    def vector_sum(a,b):return [x+y for x,y in zip(a,b)]
    for n in dag.nodes:
        if n[0]=='rational_leaf':
            value=n[1];np=value.numerator();dp=value.denominator();unit=1
            for c in list(np.dict().values())+list(dp.dict().values()):unit=math.lcm(unit,int(c.denominator()))
            def polynomial(p):return [[list(e),int(c*unit)] for e,c in p.dict().items() if c]
            a,b=polynomial(np),polynomial(dp)
            def profile(p):return [max((e[k] for e,c in p),default=0) for k in range(3)],sum(abs(c) for e,c in p).bit_length()
            nd,nm=profile(a);dd,dm=profile(b);portable.append(dict(op='rational_leaf',numerator=a,denominator=b));bounds.append((nd,nm,dd,dm))
        else:
            a,b=bounds[n[1]],bounds[n[2]]
            if n[0]=='mul':nd=vector_sum(a[0],b[0]);nm=a[1]+b[1]
            else:nd=[max(x,y) for x,y in zip(vector_sum(a[0],b[2]),vector_sum(b[0],a[2]))];nm=max(a[1]+b[3],b[1]+a[3])+1
            dd=vector_sum(a[2],b[2]);dm=a[3]+b[3];bounds.append((nd,nm,dd,dm));portable.append(dict(op=n[0],left=n[1],right=n[2]))
    nd,nm,dd,dm=bounds[output];L=max(nd)+1;bits=nm*(1+sum(nd[k]*(L+1)**k for k in range(3)))
    report=dict(schema='811.actual.physical.step.reduction.dag.v1',physical_offset=1,coordinate=j,identity='literal = shift(flux)*M - flux + weighted(output_coefficients)',nodes=len(portable),original_core_source_binding=binding,inputs=[dict(path=str(p),sha256=h) for p,h in pins],exact_char0_coordinate_replay=True,coefficient_mutations_rejected=1,source_fraction_integer_units_retained=True,naive_tree_clear_numerator_degree_bound=nd,naive_tree_clear_numerator_mass_bits_bound=nm,naive_tree_uniform_packed_bits_bound=bits,common_denominator_optimized=False,source_leaves_kernel_bound=False,source_relation_kernel_proved=False,ann_all_proved=False,new_physical_offset_created=False,seconds=time.perf_counter()-start)
    destination.write_text(json.dumps(dict(report=report,nodes=portable,output=output),separators=(',',':'))+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':main()
