"""One bounded exact kernel component for the raw9 source relation charts."""
import argparse
import json
import sys
import time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,matrix
from certificate_811_integrated_augmented_source_relations import origin,atomic_save
OUT=ROOT/'out/holonomic_source/parallel_811'


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--chart',required=True,choices=['zero','linear','constant_regular_terminal','frame'])
    ap.add_argument('--component',required=True,type=int)
    ap.add_argument('--method',choices=['inverse','solve'],default='solve')
    args=ap.parse_args();started=time.perf_counter()
    path=OUT/('actual_raw9_source_constraint_'+args.chart+'_char0.sobj')
    source=load(str(path)); chart=source['constraint']; comps=[c for c in source['components'] if c['columns']]
    comp=comps[args.component];rows,cols=comp['rows'],comp['columns']
    A=chart.matrix_from_rows_and_columns(rows,cols);F=A.base_ring();fp=GF(1000003)
    def at(f):
        den=f.denominator().change_ring(fp)(fp(4),fp(16))
        if not den:raise ArithmeticError('singular retained chart fiber')
        return fp(f.numerator().change_ring(fp)(fp(4),fp(16)))/den
    sample=A.apply_map(at).change_ring(fp)
    rr=list(sample.transpose().pivots());cc=list(sample.matrix_from_rows(rr).pivots())
    free=[i for i in range(A.nrows()) if i not in rr]
    pivot=A.matrix_from_rows_and_columns(rr,cc)
    print(json.dumps(dict(stage='exact_component_inverse',chart=args.chart,component=args.component,
                         shape=[A.nrows(),A.ncols()],rank=len(rr),nullity=len(free))),flush=True)
    right=A.matrix_from_rows_and_columns(free,cc)
    inverse=None
    if args.method=='inverse':
        inverse=pivot.inverse()
        if inverse*pivot!=matrix.identity(F,len(rr)) or pivot*inverse!=matrix.identity(F,len(rr)):
            raise ArithmeticError('exact two-sided inverse failed')
        weights=right*inverse
    else:
        weights=pivot.transpose().solve_right(right.transpose()).transpose()
    if weights*pivot!=right:
        raise ArithmeticError('exact selected pivot solve failed')
    B=matrix(F,len(free),A.nrows(),sparse=True)
    for i,f in enumerate(free):
        B[i,f]=1
        for j,p in enumerate(rr):B[i,p]=-weights[i,j]
    if B*A!=0:raise ArithmeticError('generic kernel coordinate identity failed')
    if B.apply_map(at).change_ring(fp).row_space()!=sample.left_kernel():
        raise ArithmeticError('generic kernel specialization changed source relation space')
    report=dict(status='exact_raw9_source_kernel_component',chart=args.chart,component=args.component,
        original_rows=rows,original_columns=cols,rank=len(rr),nullity=len(free),
        coefficient_field='QQ(v,N)',generic_kernel_coordinate_identities=B.nrows()*A.ncols(),
        exact_two_sided_pivot_inverse=(inverse is not None),exact_selected_pivot_solve=True,
        rank_lower_bound_from_regular_nonzero_specialized_minor=True,identity_free_columns=True,
        original_fiber_kernel_space_matches=True,
        coefficient_specialization_guards_for_all_n_proved=False,actual_source_binding_proved=False,
        generic_target_closure_proved=False,ann_all_proved=False,input=origin(path),
        seconds=time.perf_counter()-started)
    stem='actual_raw9_source_kernel_'+args.chart+'_component'+str(args.component)+'_char0'
    atomic_save(OUT/(stem+'.sobj'),dict(kernel=B,pivot_rows=rr,pivot_columns=cc,
        pivot_inverse=inverse,component=comp,report=report))
    report['artifact']=origin(OUT/(stem+'.sobj'))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
