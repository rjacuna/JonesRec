"""Select sparse source elimination pivots at a regular finite-field fiber.

The plan is a heuristic for exact symbolic elimination. Sampled zero entries
must never be used to suppress symbolic row operations or as a closure proof.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj/bench')]
from sage.all import GF,load
from certificate_811_integrated_augmented_source_relations import origin
OUT=ROOT/'out/holonomic_source/parallel_811'


def main():
    started=time.perf_counter();path=OUT/'actual_raw9_symbolic_source_projection_minor_char0.sobj'
    data=load(str(path));A=data['minor'];fp=GF(1000003)
    def sample(f):
        d=f.denominator().change_ring(fp)(4,16)
        if not d:raise ArithmeticError('source minor sample pole')
        return f.numerator().change_ring(fp)(4,16)/d
    rows={i:{j:sample(f) for j,f in enumerate(row) if f and sample(f)} for i,row in enumerate(A.rows())}
    columns=set(range(A.ncols()));plan=[];updates=0;peak=sum(map(len,rows.values()))
    while rows:
        column_counts={j:sum(j in row for row in rows.values()) for j in columns}
        _,_,i,j=min(((len(row)-1)*(column_counts[j]-1),len(row)+column_counts[j],i,j)
            for i,row in rows.items() for j in row)
        pivot=rows.pop(i);value=pivot[j];others={k:c/value for k,c in pivot.items() if k!=j}
        touched=0
        for row in rows.values():
            if j not in row:continue
            factor=row.pop(j);touched+=1
            for k,c in others.items():
                result=row.get(k,fp.zero())-factor*c;updates+=1
                if result:row[k]=result
                else:row.pop(k,None)
        columns.remove(j);peak=max(peak,sum(map(len,rows.values())))
        plan.append(dict(row=i,column=j,pivot=int(value),affected_rows=touched,pivot_tail=len(others)))
    report=dict(status='sampled_sparse_source_elimination_plan',dimension=int(A.nrows()),pivots=plan,
        sampled_scalar_updates=updates,sampled_peak_nonzero=peak,sample_field='GF(1000003)',v=4,N=16,
        selected_source_rows=data['report']['selected_rows'],selected_source_columns=data['report']['pivot_columns'],
        symbolic_elimination_checked=False,symbolic_target_closure_proved=False,
        inputs=[origin(path)],seconds=time.perf_counter()-started)
    dest=OUT/'actual_raw9_source_sparse_elimination_plan.json'
    if dest.exists():raise ValueError('immutable elimination plan already exists')
    dest.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ['inputs','pivots','selected_source_rows','selected_source_columns']}),flush=True)


if __name__=='__main__':main()
