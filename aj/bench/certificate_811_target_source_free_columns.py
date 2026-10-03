"""Find companion coordinates unaffected by any exact source relation.

This selects a minor only; no sampled rank or dependency is an Ann proof.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj/bench')]
from sage.all import GF,load,matrix
from certificate_811_integrated_augmented_source_relations import origin
OUT=ROOT/'out/holonomic_source/parallel_811'


def main():
    start=time.perf_counter()
    path=OUT/'actual_raw9_symbolic_source_projection_minor_char0.sobj'
    d=load(str(path));H=d['source_rows']
    supported={j for (i,j),f in H.dict().items() if f}
    free=[j for j in range(H.ncols()) if j not in supported]
    fp=GF(1000003);sample=fp(16);rows=[];inputs=[origin(path)]
    for i in range(10):
        path=OUT/('actual_raw9_raw_target_symbolic_N_v4_offset'+str(i)+'.sobj')
        item=load(str(path));inputs.append(origin(path));row=item['row']
        values=[]
        for j in free:
            f=row[j];den=f.denominator()(sample)
            if not den:raise ArithmeticError('raw target sample pole')
            values.append(f.numerator()(sample)/den)
        rows.append(values)
    M=matrix(fp,rows)
    piv=list(M[:9].pivots())
    report=dict(status='source_free_target_coordinate_selection',source_rows=int(H.nrows()),
        source_free_columns=free,source_free_first_nine_rank=int(M[:9].rank()),
        source_free_first_ten_rank=int(M.rank()),candidate_companion_columns=[free[j] for j in piv],
        coefficient_field='GF(1000003)(N)',selection_N=16,
        free_columns_checked_characteristic_zero=True,symbolic_closure_proved=False,
        inputs=inputs,seconds=time.perf_counter()-start)
    dest=OUT/'actual_raw9_source_free_target_columns.json'
    if dest.exists():raise ValueError('immutable selection already exists')
    dest.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ['inputs','source_free_columns']}),flush=True)


if __name__=='__main__':main()
