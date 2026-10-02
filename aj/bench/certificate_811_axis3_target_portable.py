"""Portable shared square-variable scalar target circuits, streamed as gzip JSON.

Sparse Horner groups retain polynomial sharing across all32 conditions.
Original rational denominators and the two exact clearing quotient factors
are retained for a kernel checker. Export itself proves no AnnAll theorem.
"""
import argparse,gzip,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import ZZ,load
from certificate_811_local import OUT


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--component',type=int,choices=[0,1,2,3,4],default=0)
    args=ap.parse_args();start=time.perf_counter()
    base=['axis3','component1','component2_third','component3','component4'][args.component]
    d=load(str(OUT/(base+'_target_integer_circuits.sobj')))
    P=d['polynomial_ring'];leaves=list(d['leaves']);stats=list(d['leaf_stats'])
    lookup={p:i for i,p in enumerate(leaves)}
    def leaf(p):
        p=P(p)
        if p not in lookup:
            lookup[p]=len(leaves);leaves.append(p)
            stats.append(dict(degree=[max(0,int(p.degree(x))) for x in P.gens()],
                              l1=str(sum(abs(c) for c in p.coefficients())),monomials=len(p.dict())))
        return lookup[p]
    def rational(f):return [leaf(f.numerator()),leaf(f.denominator())]
    provenance=dict(common_denominator=leaf(d['common_denominator']),
        combined_original_denominators=[leaf(p) for p in d['original_denominators']],
        local_column_denominators=[leaf(p) for p in d['local_denominators']],
        original_operator_coefficients=[rational(f) for f in d['operator_coefficients']],
        color_gauge=[rational(f) for f in d['color_gauge']],
        source_defect_coefficients=[[rational(f) for f in row] for row in d['source_defect_coefficients']],
        clearing_quotient_identities='term factors=[a_num,gamma_num,D/(a_den*gamma_den*local_D),defect_num,local_D/defect_den]')
    header=dict(schema='JonesRec.scalar_target.integer_circuit.v1',variables=['W=v²','H=N²'],
        encoding='shared integer polynomial leaves; each sparse_horner_H group is [H exponent, descending [W exponent,integer coefficient] terms]',
        polynomial_leaf_count=len(leaves),leaf_stats=stats,circuits=d['circuits'],bounds=d['bounds'],
        kronecker_stride=d['kronecker_stride'],rational_clearing_provenance=provenance,
        source_artifact=base+'_coefficient_circuit_colors14.sobj',
        normalized_column_artifact=base+'_normalized_columns_colors14.sobj',
        exact_replay_artifact=base+'_target_integer_circuits.sobj',report=d['report'],
        source_reduction_induction_kernel_checked=False,lean_kernel_checked=False,ann_all_proved=False)
    path=OUT/(base+'_target_integer_circuits_portable.json.gz')
    # Stream one leaf at a time, avoiding a second copy of millions of
    # polynomial coefficient records in memory.
    with gzip.open(path,'wt',encoding='utf8',compresslevel=6) as out:
        out.write('{')
        for key,value in header.items():out.write(json.dumps(key)+':'+json.dumps(value,separators=(',',':'))+',')
        out.write('"polynomial_leaves":[')
        for index,p in enumerate(leaves):
            grouped={}
            for (w,h),c in p.dict().items():grouped.setdefault(int(h),[]).append([int(w),str(c)])
            groups=[[h,sorted(ts,reverse=True)] for h,ts in sorted(grouped.items(),reverse=True)]
            if index:out.write(',')
            out.write(json.dumps(dict(id=index,sparse_horner_H=groups),separators=(',',':')))
        out.write(']}\n')
    report=dict(portable_path=str(path.relative_to(ROOT)),polynomial_leaves=len(leaves),
        polynomial_monomials=sum(s['monomials'] for s in stats),compressed_bytes=path.stat().st_size,
        all32_exact_char_zero_replay=d['report'].get('all32_target_defect_zeros_verified',d['report']['all32_scalar_target_defect_zeros_verified']),
        all_target_exact_char_zero_replay=d['report'].get('all_target_defect_zeros_verified',d['report'].get('all32_target_defect_zeros_verified',False)),
        kernel_checked=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    (OUT/(base+'_target_portable_report.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
