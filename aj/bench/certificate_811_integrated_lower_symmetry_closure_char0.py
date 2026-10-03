"""Resumable exact52 lower-source symmetry span/transport witnesses.

This is a genuine source-relation family produced by finite double-box
reindexing. It does not contain or assume the unchanged rawtarget Ann.
Save the pivot chart and inverse independently before coefficient replay.
Natural specialization, source and kernel certificates remain explicit debt.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,matrix
from certificate_811_local import OUT
from certificate_811_integrated_augmented_source_relations import origin,atomic_save


def publish(stem,payload,report):
    path=OUT/(stem+'.sobj');atomic_save(path,payload);report.update(artifact=origin(path),atomic_literal_readback=True)
    path.with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--stage',choices=['chart','inverse','check'],default='chart')
    args=ap.parse_args();started=time.perf_counter()
    firstpath=OUT/'actual_integrated_lower_symmetry_first_color_family_char0.sobj'
    secondpath=OUT/'actual_integrated_lower_symmetry_second_color_family_char0.sobj'
    chartpath=OUT/'actual_integrated_lower_symmetry_closure52_chart_char0.sobj'
    inversepath=OUT/'actual_integrated_lower_symmetry_closure52_inverse_char0.sobj'
    if args.stage=='chart':
        d=load(str(firstpath));HH=d['stacked_rows174'];F=HH.base_ring();fp=GF(1000003)
        def at(f):
            den=f.denominator().change_ring(fp)(fp(4),fp(16))
            if not den:raise ArithmeticError('genuine source basis has a pole at retained fiber')
            return fp(f.numerator().change_ring(fp)(fp(4),fp(16)))/den
        sample=HH.apply_map(at).change_ring(fp);rows=list(sample.transpose().pivots());B=HH.matrix_from_rows(rows)
        cols=list(sample.matrix_from_rows(rows).pivots());pivot=B.matrix_from_columns(cols)
        if len(rows)!=52 or len(cols)!=52:raise ArithmeticError('original source52 pivot chart rank changed')
        nxt=load(str(secondpath));H1=d['transported_rows174'];H2=nxt['transported_rows174']
        transported=matrix(F,[H1.row(i) if i<40 else H2.row(i-40) for i in rows])
        report=dict(status='exact_source_symmetry52_pivot_chart',source_rank=52,ambient_source_dimension=174,
            literal_basis_source_rows=rows,literal_pivot_columns=cols,
            source_family='actual40 finite reindexing rows and their40 original color images',
            characteristic_zero=True,nonzero_pivot_specialization_verified=True,
            exact_inverse_checked=False,explicit_color_witness_checked=False,
            natural_pivot_guard_proof_complete=False,kernel_finite_source_binding_complete=False,
            raw_target_contained_in_source_relation_span=False,ann_all_proved=False,
            inputs=[origin(firstpath),origin(secondpath)],seconds=time.perf_counter()-started)
        publish('actual_integrated_lower_symmetry_closure52_chart_char0',dict(field=F,basis52x174=B,
            original_pivot52=pivot,transported_basis52x174=transported,source_row_selectors=rows,pivot_columns=cols,report=report),report)
        return
    chart=load(str(chartpath));A=chart['original_pivot52'];F=A.base_ring()
    if args.stage=='inverse':
        print(json.dumps(dict(phase='exact_source52_inverse_started',source=origin(chartpath))),flush=True)
        inverse=A.inverse()
        identity=matrix.identity(F,52)
        if inverse*A!=identity or A*inverse!=identity:raise ArithmeticError('literal source52 pivot inverse failed')
        report=dict(status='exact_source_symmetry52_pivot_inverse',source_rank=52,characteristic_zero=True,
            exact_two_sided_inverse_checked=True,natural_pivot_guard_proof_complete=False,
            kernel_finite_source_binding_complete=False,ann_all_proved=False,input_artifact=origin(chartpath),
            seconds=time.perf_counter()-started)
        publish('actual_integrated_lower_symmetry_closure52_inverse_char0',dict(inverse52=inverse,report=report),report)
        return
    inverse=load(str(inversepath))['inverse52'];B=chart['basis52x174'];cols=chart['pivot_columns'];transported=chart['transported_basis52x174']
    T=transported.matrix_from_columns(cols)*inverse
    if T*B!=transported:raise ArithmeticError('literal source52 color transport does not lie in original basis span')
    allrows=load(str(secondpath))['stacked_rows174'];coverage=allrows.matrix_from_columns(cols)*inverse
    if coverage*B!=allrows:raise ArithmeticError('all120 genuine original source/color rows fail exact source52 coverage')
    denoms={f.denominator() for M in [inverse,T,coverage] for f in M.list() if f}
    factors={str(p) for den in denoms for p,m in den.factor()}
    report=dict(status='exact_source_symmetry52_color_transport_and_coverage',source_rank=52,ambient_source_dimension=174,
        literal_transport_identity='B(v,v*N)*originalC174(v,N,1)=T52(v,N)*B(v,N)',
        explicit_original_source_basis_and_transport_checked=True,all120_source_rows_covered=True,
        exact_transport_coordinate_identities=52*174,exact_coverage_coordinate_identities=120*174,
        coefficient_field='QQ(v,N)',unique_inverse_transport_coverage_denominators=len(denoms),
        unique_denominator_factors=sorted(factors),source_basis_row_selectors=chart['source_row_selectors'],
        characteristic_zero=True,natural_inverse_transport_guard_proof_complete=False,
        kernel_original_coefficient_replay_complete=False,kernel_finite_source_binding_complete=False,
        raw_target_contained_in_source_relation_span=False,raw_target_invariant_collection_proved=False,ann_all_proved=False,
        inputs=[origin(chartpath),origin(inversepath),origin(secondpath)],seconds=time.perf_counter()-started)
    publish('actual_integrated_lower_symmetry_closure52_checked_char0',dict(field=F,basis52x174=B,
        color_transport52=T,all120_source_coverage=coverage,
        exact_denominator_factorizations=[dict(denominator=den,factorization=den.factor()) for den in denoms],report=report),report)


if __name__=='__main__':main()
