"""Extract explicit raw-target closure candidates from the frozen n=2 fiber.

This is a finite-field investigation, never a characteristic-zero certificate.
Every source row is traced to its retained shard. The seven dependencies use
unchanged raw targets; the first would be the last row of a rank-nine companion
closure if its symbolic counterpart and all source bindings were proved.
"""
import collections
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / 'aj'), str(ROOT / 'aj/bench')]
from sage.all import load, matrix, vector
from certificate_811_integrated_augmented_source_relations import origin, atomic_save

OUT = ROOT / 'out/holonomic_source/parallel_811'
RAW_SHA = '519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41'
PINS = {
    'actual_integrated_raw_target_extra8_n2_at_2.sobj': '1ccf0f51345b854adeac20c81d33e8b6fc2220fa3f3ec95e2aae7d0d1bb3b03c',
    'actual_lower_qbinomial_color_first8_char0.sobj': '02beeb9a6598a9e168812a4580f4ce3fbb1143c6abb5dae0d03a74df4c151496',
    'actual_integrated_augmented_source_relation_projection_lower_symmetry_through4_n2.sobj': '168f3e8601cd8561caa9f08fd75ac69849ad7bfae9cc0c9ed665ba2950875613',
}


def sparse(row):
    return [[i, int(x)] for i, x in enumerate(row) if x]


def shard_rows(report):
    """Preserve the original assembler's stored shard order, not numeric sort."""
    rows, labels = [], []
    for entry in report['shards']:
        path = Path(entry['path'])
        if origin(path)['sha256'] != entry['sha256']:
            raise ArithmeticError('source shard hash changed')
        d = load(str(path)); meta = d['report']
        family = meta.get('family')
        if family is None:
            name = path.stem
            prefix = 'actual_integrated_augmented_source_relations_'
            family = name[len(prefix):].rsplit('_', 3)[0] if name.startswith(prefix) else 'lower_symmetry'
        for i, row in enumerate(d['relations'].rows()):
            rows.append(row)
            labels.append(dict(family=family, original_row=int(meta['start']) + i,
                               source_color=int(meta.get('n', meta.get('color', 2))),
                               shard=entry, shard_row=i))
    return rows, labels


def main():
    started = time.perf_counter()
    if origin(ROOT / 'out/qholo/8_11_ahat.json')['sha256'] != RAW_SHA:
        raise ArithmeticError('original raw Ahat changed')
    payloads = {}
    for name, sha in PINS.items():
        if origin(OUT / name)['sha256'] != sha:
            raise ArithmeticError('frozen closure input changed: ' + name)
        payloads[name] = load(str(OUT / name))
    raw, relations, old = [payloads[n] for n in PINS]
    U = raw['unchanged_raw_target_rows16']; B = relations['joined_relation_basis']
    F = U.base_ring(); prime = int(F.characteristic())
    cols = relations['pivot_columns']; inv = relations['pivot_inverse']
    W = U.matrix_from_columns(cols) * inv
    P = U - W * B
    if P != raw['projected_raw_target_rows16']:
        raise ArithmeticError('original raw projection changed')
    K = P[:9, :]; piv = list(K.pivots())
    if len(piv) != 9:
        raise ArithmeticError('candidate first-nine chart is singular')
    A = P[9:, :].matrix_from_columns(piv) * K.matrix_from_columns(piv).inverse()
    if A * K != P[9:, :]:
        raise ArithmeticError('seven literal projected dependencies fail')
    L = W[9:, :] - A * W[:9, :]
    if U[9:, :] != A * U[:9, :] + L * B:
        raise ArithmeticError('seven original raw dependencies fail')

    basepath = OUT / 'actual_integrated_augmented_source_relation_projection_born_faces_first_terminal_n2.sobj'
    base = load(str(basepath)); base_rows, base_labels = shard_rows(base['report'])
    extra_rows, extra_labels = shard_rows(old['report'])
    H = matrix(F, base_rows + extra_rows)
    if H != old['relation_matrix']:
        raise ArithmeticError('original source shard order/provenance does not reproduce H')
    labels = base_labels + extra_labels
    old_ids = list(old['independent_relation_rows'])
    old_basis = H.matrix_from_rows(old_ids)
    added = relations['lifted_source_rows28']
    joined = old_basis.stack(added); selected = list(joined.transpose().pivots())
    if joined.matrix_from_rows(selected) != B:
        raise ArithmeticError('original diagnostic384 basis selectors differ')
    recipes = relations['report']['finite_field_lift']['literal_lift_recipes']
    joined_labels = [labels[i] for i in old_ids] + [dict(family='qbinomial', original_row=i, recipe=r) for i, r in enumerate(recipes)]
    basis_labels = [joined_labels[i] for i in selected]
    used = sorted({i for row in L.rows() for i, x in enumerate(row) if x})
    first_used = [i for i, x in enumerate(L.row(0)) if x]
    families = sorted({label['family'] for label in basis_labels})
    ablations = {}
    # Test necessity only relative to this frozen supplied basis at this fiber.
    for family in families:
        ids = [i for i, label in enumerate(basis_labels) if label['family'] != family]
        bank = U[:9, :].stack(B.matrix_from_rows(ids))
        before = int(bank.rank())
        after = int(bank.stack(U[9:10, :]).rank())
        ablations[family] = dict(bank_rank=before, with_next_target_rank=after,
                                 next_target_representable=(after == before))
    companion = matrix(F, 9, 9)
    for i in range(8): companion[i, i+1] = 1
    companion[8, :] = A.row(0)
    compact = dict(schema='8_11.raw_target.closure.fiber.witness.v1', prime=prime,
        v=4, n=2, ambient_dimension=1319, raw_operator_sha256=RAW_SHA,
        target_base_colors=list(range(2, 18)), raw_rows=[sparse(r) for r in U.rows()],
        source_basis_rows=[sparse(r) for r in B.rows()],
        target_weights=[[int(x) for x in r] for r in A.rows()],
        source_weights=[sparse(r) for r in L.rows()],
        source_basis_provenance=basis_labels,
        characteristic_zero=False, generic_closure_proved=False, ann_all_proved=False)
    report = dict(status='explicit_frozen_raw9_closure_candidate', field=dict(prime=prime,v=4,n=2),
        identity='U[9:16] = target_weights * U[0:9] + source_weights * B384',
        target_base_colors=list(range(2,18)), coefficient_coordinate_checks=7*1319,
        first_nine_pivot_columns=[int(i) for i in piv],
        first_dependency_target_coefficients=[int(x) for x in A.row(0)],
        first_dependency_used_source_rows=first_used,
        first_dependency_source_families=dict(collections.Counter(basis_labels[i]['family'] for i in first_used)),
        all_seven_used_source_rows=used,
        all_seven_source_families=dict(collections.Counter(basis_labels[i]['family'] for i in used)),
        family_ablation_at_single_fiber=ablations,
        companion_last_coefficient_nonzero=bool(A[0,8]),
        source_dependencies_minimal=False, characteristic_zero=False,
        shifted_companion_identity_proved=False, generic_target_closure_proved=False,
        required_source_relations_kernel_complete=False, ann_all_proved=False,
        inputs=[origin(OUT/n) for n in PINS] + [origin(basepath)],
        raw_operator_sha256=RAW_SHA, seconds=time.perf_counter()-started)
    stem = 'actual_raw9_closure_witness_n2'
    jp = OUT/(stem+'.json'); cp = OUT/(stem+'_portable.json')
    if jp.exists() or cp.exists():
        raise ValueError('preserve immutable existing closure witness')
    cp.write_text(json.dumps(compact,separators=(',',':'))+'\n')
    report['portable_artifact'] = origin(cp)
    atomic_save(OUT/(stem+'.sobj'),dict(target_weights=A,source_weights=L,
        candidate_companion9=companion,source_basis_provenance=basis_labels,report=report))
    report['artifact'] = origin(OUT/(stem+'.sobj'))
    jp.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ['inputs','first_dependency_used_source_rows','all_seven_used_source_rows']}),flush=True)


if __name__ == '__main__':
    main()
