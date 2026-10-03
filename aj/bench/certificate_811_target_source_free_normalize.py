"""Remove recorded scalar contents from seven source-free target coordinates.

Every original selected coordinate is replayed exactly over GF(p)(N).
The normalization is a search representation, not an Ann certificate.
"""
import functools,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj/bench')]
from sage.all import GF,load,matrix,vector,gcd,lcm
from certificate_811_integrated_augmented_source_relations import origin,atomic_save
OUT=ROOT/'out/holonomic_source/parallel_811'


def main():
    started=time.perf_counter();selection=OUT/'actual_raw9_source_free_target_columns.json'
    data=json.loads(selection.read_text());columns=data['candidate_companion_columns']
    if len(columns)!=7 or not data['free_columns_checked_characteristic_zero']:
        raise ValueError('missing exact source-free coordinate selection')
    rows=[];scalars=[];inputs=[origin(selection)];degrees=[];samples=[]
    for i in range(10):
        path=OUT/('actual_raw9_raw_target_symbolic_N_v4_offset'+str(i)+'.sobj')
        row=load(str(path))['row'];inputs.append(origin(path));F=row.base_ring();P=F.ring()
        selected=[row[j] for j in columns]
        den=functools.reduce(lcm,(f.denominator() for f in selected),P.one())
        nums=[P(f*den) for f in selected]
        content=functools.reduce(gcd,(f for f in nums if f),P.zero())
        if not content:raise ArithmeticError('selected target is zero')
        primitive=[f//content for f in nums];scale=F(content)/F(den)
        if any(scale*f!=original for f,original in zip(primitive,selected)):
            raise ArithmeticError('normalized raw coordinate differs from input')
        j=next(j for j,f in enumerate(primitive) if f)
        if (scale+1)*primitive[j]==selected[j]:raise ArithmeticError('normalization mutation escaped')
        rows.append(primitive);scalars.append(scale)
        degrees.append(dict(offset=i,original_max_degree=int(max(max(f.numerator().degree(),f.denominator().degree()) for f in selected)),
            primitive_max_degree=int(max(f.degree() for f in primitive)),content_degree=int(content.degree()),denominator_degree=int(den.degree())))
        samples.append([f(GF(1000003)(16)) for f in primitive])
        print(json.dumps(dict(stage='selected_row_normalized',**degrees[-1],seconds=time.perf_counter()-started)),flush=True)
    sample=matrix(GF(1000003),samples);ids=list(map(int,sample[:9].transpose().pivots()))
    report=dict(status='source_free_raw_target_normalization',selected_columns=columns,
        sampled_independent_rows=ids,raw_coordinate_replays=70,mutations_rejected=10,
        field='GF(1000003)(N)',degrees=degrees,inputs=inputs,
        symbolic_companion_proved=False,ann_all_proved=False,seconds=time.perf_counter()-started)
    stem='actual_raw9_source_free_target_normalization'
    atomic_save(OUT/(stem+'.sobj'),dict(normalized_rows=matrix(P,rows),raw_scalars=vector(F,scalars),report=report))
    report['artifact']=origin(OUT/(stem+'.sobj'))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ['inputs','degrees']}),flush=True)


if __name__=='__main__':main()
