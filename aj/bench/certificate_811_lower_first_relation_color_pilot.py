"""Bounded new q-binomial/born-lower relation pullbacks at the frozen fiber.

Only the28 newly proved moment source relations and one true born3-lower
source row are transported through frozen Phi2.  The old384 space and the
unchanged raw8 target rows are retained literally.  This is finite-field
rank evidence, not a generic transport or annihilation certificate.
"""
import hashlib
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,matrix,vector
from certificate_811_integrated_augmented_source_relations import atomic_save,origin

OUT = ROOT/'out/holonomic_source/parallel_811'
PINS = [
    ('actual_lower_qbinomial_color_first8_char0.sobj','02beeb9a6598a9e168812a4580f4ce3fbb1143c6abb5dae0d03a74df4c151496'),
    ('actual_integrated_augmented_color1319_n2.sobj','31f8d670ea48243a8a8a8715a00ed9d8fd6b2208f84de9d1e55953a9400a3201'),
    ('actual_integrated_raw_row_collection_n2_rows8_at_2.sobj','15a2f90ca4e07f5c948f1266a5275fa58ce8307a2de28d8c0e88f34ec5472e8d'),
    ('actual_lower_first_born3_lower_source_recipe.json','2de4c54b330d5e8b5bf24204be598ee210b8161b73ab6fc512bbe2de800be1fe'),
]
RAW_SHA='519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41'


def main():
    started=time.perf_counter();paths=[OUT/name for name,_ in PINS]
    for path,(_,pin) in zip(paths,PINS):
        if origin(path)['sha256'] != pin:
            raise ValueError('immutable source/transport/rawtarget artifact changed')
    if origin(ROOT/'out/qholo/8_11_ahat.json')['sha256'] != RAW_SHA:
        raise ValueError('unchanged raw operator fingerprint differs')
    old,color,target=[load(str(p)) for p in paths[:3]]
    recipe=json.loads(paths[3].read_text())
    F=GF(1000003);v=F(4);dim=1319
    B=old['joined_relation_basis'];oldactual=color['actual_old1319'];newactual=color['actual_new1319']
    Phi=color['color1319']
    if B.nrows()!=384 or B.ncols()!=dim or Phi.nrows()!=dim or Phi.ncols()!=dim:
        raise ArithmeticError('frozen genuine source/color layout differs')
    if Phi*oldactual!=newactual or any(B*oldactual):
        raise ArithmeticError('frozen source/color or genuine relation readback fails')
    print(json.dumps(dict(stage='frozen384_source_and_Phi_readback',seconds=time.perf_counter()-started)),flush=True)

    def coefficient(n):
        rec=recipe['zero_row_coefficient2'];N=v**n
        def polynomial(terms):
            return sum((F(a)/F(b)*v**e[0]*N**e[1] for e,a,b in terms),F(0))
        den=polynomial(rec['denominator'])
        if not den:
            raise ArithmeticError('original source-row coefficient guard fails')
        return polynomial(rec['numerator'])/den

    def moment_rows(n):
        c=coefficient(n);rows=[]
        for offset in [j*174 for j in range(6)]+[1068]:
            for t in range(4):
                r=vector(F,dim);r[offset+150+t]=1;r[offset+158+t]=c;rows.append(r)
        return matrix(F,rows)

    def born_row(n):
        r=vector(F,dim);r[1303]=1;r[1307]=coefficient(n);return r

    if moment_rows(2)!=old['lifted_source_rows28']:
        raise ArithmeticError('new moment row recipes differ from pinned28 source rows')
    born2,born3=born_row(2),born_row(3)
    next_rows=moment_rows(3).stack(matrix(F,[born3]))
    if any(next_rows*newactual) or born2.dot_product(oldactual):
        raise ArithmeticError('new genuine source relations fail original n2/n3 sources')
    pullbacks=next_rows*Phi
    if any(pullbacks*oldactual):
        raise ArithmeticError('next-color source pullback loses actual source zero')
    additions=matrix(F,[born2]).stack(pullbacks)
    if additions.nrows()!=30:
        raise ArithmeticError('bounded new source pilot exceeds30 rows')
    print(json.dumps(dict(stage='new29_relations_original_Phi_pullback',new_rows=30,
                          seconds=time.perf_counter()-started)),flush=True)

    basecols=old['pivot_columns'];baseinv=old['pivot_inverse']
    def mod_old(row):
        return row-vector(F,[row[j] for j in basecols])*baseinv*B
    born_projection=mod_old(born2)
    relay_projection=matrix(F,[mod_old(row) for row in pullbacks.rows()])
    stage_ranks=[];running=B
    for label,rows in [('born3_actual_lower_row',matrix(F,[born2])),
                       ('new28_moment_next_color_pullbacks',pullbacks[:28,:]),
                       ('born3_actual_lower_next_color_pullback',pullbacks[28:,:])]:
        joined=running.stack(rows);keep=list(joined.transpose().pivots())
        running=joined.matrix_from_rows(keep)
        stage_ranks.append(dict(family=label,rows=rows.nrows(),joined_rank=len(keep)))
    if any(running*oldactual):
        raise ArithmeticError('enlarged source basis loses genuine contraction')
    cols=list(running.pivots());inverse=running.matrix_from_columns(cols).inverse()
    U=matrix(F,[target['rows'][i] for i in target['target_base_colors']])
    if U.nrows()!=8:
        raise ArithmeticError('unchanged raw target collection no longer has8 rows')
    projected=matrix(F,[r-vector(F,[r[j] for j in cols])*inverse*running for r in U.rows()])
    if any(projected*oldactual):
        raise ArithmeticError('unchanged raw target projection loses actual contraction')
    prefix_ranks=[int(projected[:j,:].rank()) for j in range(1,9)]
    report=dict(status='new_actual_lower_self_and_born_lower_next_color_finite_pilot',
        field=dict(prime=1000003,v=4,n=2,next_n=3),source_blocks=[1068,174,55,11,11],
        old_relation_rank=384,new_relation_rows=30,new_source_relation_basis_rank=int(running.nrows()),
        independent_new_relations=int(running.nrows())-384,stage_ranks=stage_ranks,
        current_born_lower_row_outside_old384=bool(born_projection),
        new28_moment_next_color_rows_outside_old384=sum(bool(r) for r in relay_projection[:28,:].rows()),
        born_lower_next_color_row_outside_old384=bool(relay_projection.row(28)),
        actual_old_new_source_contractions_replayed=30,all29_next_source_relations_zero=True,
        all29_original_Phi_pullbacks_zero_on_actual_source=True,
        unchanged_raw_target_prefix_ranks=prefix_ranks,
        unchanged_raw_target_projected_nonzero=[sum(bool(a) for a in r) for r in projected.rows()],
        previous_raw8_prefix_ranks=list(range(1,9)),previous_raw8_projected_nonzero=[288]*8,
        raw_operator_sha256=RAW_SHA,raw_operator_integer_rows=457100,raw_target_divided=False,
        all_original_source_blocks_endpoints_and_affine15_child_retained=True,
        moment28_actual_source_kernel_commit='c0f6a29',born_lower_actual_source_kernel_binding_separate=True,
        characteristic_zero=False,generic_augmented_color_transport_kernel_binding_complete=False,
        generic_target_invariant_collection_proved=False,ann_all_proved=False,
        source_artifacts=[origin(p) for p in paths],seconds=time.perf_counter()-started)
    destination=OUT/'actual_lower_first_relation_color_pilot_n2.sobj'
    atomic_save(destination,dict(relation_basis=running,pivot_columns=cols,pivot_inverse=inverse,
        unchanged_raw_target_rows=U,unchanged_raw_target_projection=projected,
        current_born_lower_row=born2,next_source_relation_rows29=next_rows,
        original_Phi_pullback_rows29=pullbacks,original_next_color_row_projections=relay_projection,report=report))
    report.update(artifact=origin(destination),atomic_literal_readback=True)
    jp=destination.with_suffix('.json')
    if jp.exists():raise ValueError('preserve completed bounded source pullback diagnostic')
    jp.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
