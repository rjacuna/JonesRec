"""Retain each full raw target residual after the exact seven-row projection.

One offset per guarded job preserves completed coordinates/certificates.
No scalar contents are discarded and no source relation is assumed zero.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj/bench')]
from sage.all import load,vector
from certificate_811_integrated_augmented_source_relations import origin,atomic_save
OUT=ROOT/'out/holonomic_source/parallel_811'


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--offset',type=int,choices=[7,8,9],required=True)
    args=ap.parse_args();started=time.perf_counter()
    projection=OUT/'actual_raw9_source_free_target_projection.sobj'
    cert=load(str(projection));weights=cert['raw_target_weights'];F=weights.base_ring()
    rows=[];inputs=[origin(projection)]
    for i in list(range(7))+[args.offset]:
        path=OUT/('actual_raw9_raw_target_symbolic_N_v4_offset'+str(i)+'.sobj')
        rows.append(load(str(path))['row']);inputs.append(origin(path))
    coefficients=weights.row(args.offset-7)
    residual=[]
    for j in range(1319):
        residual.append(rows[-1][j]-sum((a*row[j] for a,row in zip(coefficients,rows[:-1]) if a and row[j]),F.zero()))
        if (j+1)%256==0:print(json.dumps(dict(stage='raw_residual_coordinates',offset=args.offset,
            completed=j+1,seconds=time.perf_counter()-started)),flush=True)
    row=vector(F,residual)
    if any(row[j] for j in cert['source_free_columns']):raise ArithmeticError('source-free residual is nonzero')
    report=dict(status='exact_full_raw_target_residual',offset=args.offset,coefficient_field='GF(1000003)(N)',
        source_free_coordinates_checked=len(cert['source_free_columns']),nonzero=int(sum(bool(f) for f in row)),
        coordinate_count=1319,raw_scalar_contents_retained=True,characteristic_zero=False,
        symbolic_target_closure_proved=False,inputs=inputs,seconds=time.perf_counter()-started)
    stem='actual_raw9_source_projected_target_residual_offset'+str(args.offset)
    atomic_save(OUT/(stem+'.sobj'),dict(row=row,raw_base_weights=coefficients,report=report))
    report['artifact']=origin(OUT/(stem+'.sobj'))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='inputs'}),flush=True)


if __name__=='__main__':main()
