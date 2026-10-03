"""Assemble bounded exact source-constraint kernels for the raw9 investigation."""
import collections
import json
import sys
import time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,matrix,vector
from certificate_811_integrated_augmented_source_relations import origin,atomic_save
OUT=ROOT/'out/holonomic_source/parallel_811'
CHARTS=['zero','linear','constant_regular_terminal','frame']


def main():
    started=time.perf_counter();entries=[];inputs=[]
    for chart in CHARTS:
        path=OUT/('actual_raw9_source_constraint_'+chart+'_char0.sobj')
        d=load(str(path)); A=d['constraint']; F=A.base_ring();fp=GF(1000003);inputs.append(origin(path))
        def at(f):
            den=f.denominator().change_ring(fp)(fp(4),fp(16))
            if not den:raise ArithmeticError('retained generic coefficient guard failed')
            return fp(f.numerator().change_ring(fp)(fp(4),fp(16)))/den
        basis=[];ci=0;rank=0
        for c in d['components']:
            rows,cols=c['rows'],c['columns']
            if not cols:
                for i in rows:
                    row=vector(F,174);row[i]=1;basis.append(row)
                continue
            small=A.matrix_from_rows_and_columns(rows,cols)
            sample=small.apply_map(at).change_ring(fp);r=int(sample.rank());rank+=r
            if r<len(rows):
                kp=OUT/('actual_raw9_source_kernel_'+chart+'_component'+str(ci)+'_char0.sobj')
                kd=load(str(kp));inputs.append(origin(kp));B=kd['kernel']
                if kd['component']!=c or B*small!=0 or B.nrows()!=len(rows)-r:
                    raise ArithmeticError('component basis failed exact readback')
                for rr in B.rows():
                    row=vector(F,174)
                    for i,x in zip(rows,rr):row[i]=x
                    basis.append(row)
            # A regular nonzero specialized r-minor proves generic rank>=r.
            # Each component's full nullity is supplied above, proving equality.
            ci+=1
        B=matrix(F,basis)
        if B*A!=0 or B.nrows()!=174-rank:
            raise ArithmeticError('assembled generic source kernel failed')
        old=load(str(OUT/'actual_integrated_third_residual_extended_n2.sobj'))
        retained=next(k for k in old['kernel_constraints'] if k['kind']==chart)
        if B.apply_map(at).change_ring(fp).row_space()!=retained['basis'].row_space():
            raise ArithmeticError('symbolic source kernel does not lift original family')
        dens={f.denominator() for f in B.list() if f}
        factors=sorted({str(g) for p in dens for g,_ in p.factor()})
        entries.append(dict(chart=chart,kernel=B,rank=rank,nullity=B.nrows(),denominator_factors=factors))
    report=dict(status='exact_raw9_four_source_kernel_families',coefficient_field='QQ(v,N)',
        families=[dict(chart=e['chart'],rank=int(e['rank']),nullity=int(e['nullity']),
                       kernel_nonzero=sum(bool(f) for f in e['kernel'].list()),
                       denominator_factors=e['denominator_factors']) for e in entries],
        total_source_primitives=sum(int(e['nullity']) for e in entries),
        exact_kernel_matrix_identities=True,original_fiber_source_spaces_recovered=True,
        generic_rank_certified_by_regular_specialization_and_exact_nullspace=True,
        actual_finite_sum_source_rows_assembled=False,natural_denominator_guards_proved=False,
        generic_target_closure_proved=False,kernel_lean_checked=False,ann_all_proved=False,
        inputs=inputs,seconds=time.perf_counter()-started)
    stem='actual_raw9_source_kernel_families_char0'
    atomic_save(OUT/(stem+'.sobj'),dict(families=entries,report=report))
    report['artifact']=origin(OUT/(stem+'.sobj'))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
