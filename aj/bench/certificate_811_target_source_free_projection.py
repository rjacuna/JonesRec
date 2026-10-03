"""Eliminate seven exact source-free target directions over GF(p)(N).

Retain all raw row scalars. This is a symbolic modular projection, not a
characteristic-zero target closure or a Lean annihilation theorem.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj/bench')]
from sage.all import load,matrix,vector
from certificate_811_integrated_augmented_source_relations import origin,atomic_save
OUT=ROOT/'out/holonomic_source/parallel_811'


def main():
    started=time.perf_counter();normpath=OUT/'actual_raw9_source_free_target_normalization.sobj'
    data=load(str(normpath));M=data['normalized_rows'];scalars=data['raw_scalars'];F=scalars.base_ring()
    ids=data['report']['sampled_independent_rows']
    if ids!=list(range(7)):raise ValueError('unexpected sampled target minor')
    selection=OUT/'actual_raw9_source_free_target_columns.json'
    free=json.loads(selection.read_text())['source_free_columns']
    B=M.matrix_from_rows(ids).change_ring(F)
    print(json.dumps(dict(stage='symbolic_free_minor_inverse_started',dimension=7,
        maximum_polynomial_degree=int(max(f.numerator().degree() for f in B.list() if f)))),flush=True)
    inverse=B.inverse()
    if B*inverse!=matrix.identity(F,7):raise ArithmeticError('source-free minor inverse replay failed')
    coeff=M[7:].change_ring(F)*inverse
    weights=matrix(F,[[scalars[7+i]*coeff[i,j]/scalars[j] for j in range(7)] for i in range(3)])
    print(json.dumps(dict(stage='raw_free_projection_weights_reconstructed',seconds=time.perf_counter()-started)),flush=True)
    rows=[];inputs=[origin(normpath),origin(selection)]
    for i in range(10):
        path=OUT/('actual_raw9_raw_target_symbolic_N_v4_offset'+str(i)+'.sobj')
        rows.append(load(str(path))['row']);inputs.append(origin(path))
    active=[j for j in free if any(row[j] for row in rows)]
    checked=0
    for i in range(3):
        for j in active:
            if rows[7+i][j]!=sum((weights[i,k]*rows[k][j] for k in range(7)),F.zero()):
                raise ArithmeticError('source-free projection fails outside selected minor: '+str((i,j)))
            checked+=1
        print(json.dumps(dict(stage='all_source_free_coordinates_replayed',offset=7+i,
            active_coordinates=len(active),seconds=time.perf_counter()-started)),flush=True)
    report=dict(status='exact_symbolic_modular_source_free_projection',coefficient_field='GF(1000003)(N)',
        base_target_rows=ids,residual_target_rows=[7,8,9],source_free_coordinates=len(free),
        active_source_free_coordinates=len(active),exact_coordinate_checks=checked,
        raw_scalar_contents_restored=True,characteristic_zero=False,symbolic_target_closure_proved=False,
        kernel_lean_checked=False,inputs=inputs,seconds=time.perf_counter()-started)
    stem='actual_raw9_source_free_target_projection'
    atomic_save(OUT/(stem+'.sobj'),dict(raw_target_weights=weights,source_free_columns=free,report=report))
    report['artifact']=origin(OUT/(stem+'.sobj'))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='inputs'}),flush=True)


if __name__=='__main__':main()
