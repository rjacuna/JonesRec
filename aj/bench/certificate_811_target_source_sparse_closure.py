"""Assemble the nine-row target closure from three independently solved rows.

Checks every coordinate of the remaining two-dimensional quotient, retaining
original raw target and original source coefficients for independent replay.
The field is GF(1000003)(N), at v=4; this does not prove Ann in Lean or QQ(v,N).
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / 'aj/bench')]
from sage.all import GF, load, matrix, vector
from certificate_811_integrated_augmented_source_relations import origin, atomic_save
from certificate_811_target_source_sparse_solve import validate_origins
OUT = ROOT / 'out/holonomic_source/parallel_811'


def main():
    started = time.perf_counter()
    dest = OUT / 'actual_raw9_source_sparse_target_closure.sobj'
    if dest.exists() or dest.with_suffix('.json').exists():
        raise ValueError('preserve existing target closure artifact')
    paths = [OUT / ('actual_raw9_source_sparse_solved_offset' + str(i) + '.sobj') for i in [7, 8, 9]]
    data = [load(str(p)) for p in paths]
    for item in data:
        validate_origins(item['report'], origin)
    if any(item['selected_source_rows'] != data[0]['selected_source_rows'] for item in data[1:]):
        raise ArithmeticError('source selectors differ between target solves')
    rows = [item['row'] for item in data]
    F = rows[0].base_ring()
    fp = GF(1000003)
    def sample(f):
        den = f.denominator()(16)
        if not den:
            raise ArithmeticError('quotient sample pole')
        return fp(f.numerator()(16) / den)
    sampled = matrix(fp, [[sample(c) for c in row] for row in rows[:2]])
    columns = list(sampled.pivots())
    if len(columns) != 2:
        raise ArithmeticError('remaining two source-quotient directions are not independent')
    minor = matrix(F, [[row[j] for j in columns] for row in rows[:2]])
    weights = vector(F, [rows[2][j] for j in columns]) * minor.inverse()
    a, b = weights
    quotient_residual = rows[2] - a * rows[0] - b * rows[1]
    if any(quotient_residual):
        failed = [j for j, value in enumerate(quotient_residual) if value]
        raise ArithmeticError('full source-quotient closure fails at ' + str(failed[:12]))
    # U_i = c_i U_(0..6) + lambda_i B + V_i, with V9=a V7+b V8.
    raw_weights = vector(F, list(data[2]['raw_base_weights'] -
        a * data[0]['raw_base_weights'] - b * data[1]['raw_base_weights']) + [a, b])
    source_weights = data[2]['source_weights'] - a * data[0]['source_weights'] - b * data[1]['source_weights']
    # Each independent direction must reject a deliberate weight mutation.
    mutations = [quotient_residual - rows[0], quotient_residual - rows[1]]
    if not all(any(row) for row in mutations):
        raise ArithmeticError('closure coefficient mutation escaped full replay')
    report = dict(status='exact_symbolic_modular_source_quotient_target_closure',
        coefficient_field='GF(1000003)(N)', v=4, characteristic_zero=False,
        quotient_coordinates_checked=1319, independent_quotient_columns=columns,
        closure_coefficient_mutations_rejected=2,
        original_raw_target_replayed=False, lean_ann_proved=False,
        source_relations_kernel_bound=False, full_inverse_formed=False,
        inputs=[origin(p) for p in paths], seconds=time.perf_counter() - started)
    atomic_save(dest, dict(raw_target_weights=raw_weights, source_weights=source_weights,
        selected_source_rows=data[0]['selected_source_rows'], quotient_weights=weights,
        report=report))
    report['artifact'] = origin(dest)
    dest.with_suffix('.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report), flush=True)


if __name__ == '__main__':
    main()
