"""Bounded source solve, closure, or original-row replay over QQ(v,N).

These exact coefficient certificates do not prove their source relations or
all-index annihilation. Run each stage separately through memory_guard.
"""
import argparse
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / 'aj/bench')]
from sage.all import GF, load, matrix, vector
from certificate_811_integrated_augmented_source_relations import origin
from certificate_811_target_source_sparse_solve import solve_from_history, validate_origins
from monic_fraction_units import normalize_fraction_units
from literal_serialization_equal import atomic_literal_save
from streaming_sage_pickle import load
from normalized_rational_solve import right_solve

OUT = ROOT / 'out/holonomic_source/parallel_811'
SOURCE = OUT / 'actual_raw9_symbolic_source_projection_minor_char0.sobj'
CLOSURE = OUT / 'actual_raw9_source_sparse_target_closure_char0.sobj'
RAW_SHA = '519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41'


def normalized_row(row):
    return row.apply_map(normalize_fraction_units)


def row_difference(left, right):
    if len(left)!=len(right):raise ValueError('row difference dimensions differ')
    return vector(left.base_ring(), [normalize_fraction_units(a-b) for a,b in zip(left,right)])


def saved(path):
    item = load(str(path))
    validate_origins(item['report'], origin)
    return item


def preserve(path):
    if path.exists() or path.with_suffix('.json').exists():
        raise ValueError('preserve existing coefficient certificate: ' + str(path))


def publish(path, payload, report):
    report['save_replay']='literal_numerators_denominators'
    report['scalar_units']='monic_denominator'
    payload['report'] = report
    atomic_literal_save(path,payload)
    report['artifact'] = origin(path)
    path.with_suffix('.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report), flush=True)


def solved_path(offset):
    return OUT / ('actual_raw9_source_sparse_solved_char0_offset'+str(offset)+'.sobj')


def raw_path(offset):
    return OUT / ('actual_raw9_raw_target_char0_offset'+str(offset)+'.sobj')


def check_raw(item, offset):
    report = item['report']
    if (report['coefficient_field'] != 'QQ(v,N)' or report['raw_content_divided']
            or report['raw_operator_sha256'] != RAW_SHA or report['offset'] != offset
            or report['literal_raw_rows'] != 457100):
        raise ArithmeticError('expected unchanged original target row at offset '+str(offset))


def solve(offset, started):
    destination = solved_path(offset)
    preserve(destination)
    echelon = OUT / 'actual_raw9_source_sparse_char0_step239.sobj'
    projected = OUT / ('actual_raw9_source_projected_target_char0_offset'+str(offset)+'.sobj')
    state, source, residual = [saved(p) for p in [echelon, SOURCE, projected]]
    if (state['report']['end'] != 239 or len(state['pivots']) != 239 or state['rows']
            or state['report']['coefficient_field'] != 'QQ(v,N)'):
        raise ArithmeticError('incomplete characteristic-zero source elimination')
    if residual['report']['coefficient_field'] != 'QQ(v,N)':
        raise ArithmeticError('wrong target coefficient field')
    row = normalized_row(residual['row'])
    F = row.base_ring()
    columns = source['report']['pivot_columns']
    coefficients = vector(F, solve_from_history(state['pivots'], [row[j] for j in columns], F.zero(), normalize_fraction_units))
    replay = [F.zero() for _ in range(1319)]
    original = source['selected_rows']
    if original.base_ring() != F:
        raise ArithmeticError('source and target coefficient fields differ')
    for (i, j), value in original.dict().items():
        if coefficients[i] and value:
            replay[j] = normalize_fraction_units(replay[j]+coefficients[i]*normalize_fraction_units(F(value)))
    remainder = row_difference(row,vector(F, replay))
    if any(remainder[j] for j in columns):
        raise ArithmeticError('original source minor replay fails')
    free = residual['source_free_columns']
    if len(free) != 423 or any(remainder[j] for j in free):
        raise ArithmeticError('original source-free replay fails')
    mutation = next(i for i, weight in enumerate(coefficients) if weight)
    if not any(row[j]-(replay[j]+original[mutation,j]) for j in columns):
        raise ArithmeticError('source coefficient mutation escaped original minor replay')
    report = dict(status='exact_char0_sparse_source_solve', offset=offset,
        coefficient_field='QQ(v,N)', characteristic_zero=True,
        original_minor_coordinates_checked=len(columns), full_coordinates_retained=1319,
        source_free_coordinates_checked=len(free), coefficient_mutations_rejected=1,
        nonzero=sum(bool(f) for f in remainder), full_inverse_formed=False,
        symbolic_target_closure_proved=False, lean_ann_proved=False,
        source_relations_kernel_bound=False,
        inputs=[origin(p) for p in [echelon, SOURCE, projected]], seconds=time.perf_counter()-started)
    publish(destination, dict(row=remainder, source_weights=coefficients,
        raw_base_weights=residual['raw_base_weights'],
        selected_source_rows=source['report']['selected_rows']), report)


def close(started):
    preserve(CLOSURE)
    paths = [solved_path(i) for i in [7, 8, 9]]
    items = [saved(p) for p in paths]
    if any(item['report']['coefficient_field'] != 'QQ(v,N)' for item in items):
        raise ArithmeticError('wrong closure coefficient field')
    if any(item['selected_source_rows'] != items[0]['selected_source_rows'] for item in items):
        raise ArithmeticError('source selectors differ')
    rows = [normalized_row(item['row']) for item in items]
    F = rows[0].base_ring()
    fp = GF(1000003)
    def sample(f):
        denominator = f.denominator().change_ring(fp)(4, 16)
        if not denominator:
            raise ArithmeticError('column-selection specialization pole')
        return fp(f.numerator().change_ring(fp)(4, 16)/denominator)
    # The sample selects columns only. The full identity below is over QQ(v,N).
    columns = list(matrix(fp, [[sample(f) for f in row] for row in rows[:2]]).pivots())
    if len(columns) != 2:
        raise ArithmeticError('expected two independent residual directions')
    minor = matrix(F, [[row[j] for j in columns] for row in rows[:2]])
    a, b = right_solve(vector(F, [rows[2][j] for j in columns]),minor)
    a,b=map(normalize_fraction_units,[a,b])
    remainder = row_difference(row_difference(rows[2],a*rows[0]),b*rows[1])
    if any(remainder):
        raise ArithmeticError('full characteristic-zero quotient identity fails')
    if not all(any(remainder-row) for row in rows[:2]):
        raise ArithmeticError('closure weight mutation is undetectable')
    base_weights=row_difference(row_difference(normalized_row(items[2]['raw_base_weights']),
        a*normalized_row(items[0]['raw_base_weights'])),b*normalized_row(items[1]['raw_base_weights']))
    weights = vector(F, list(base_weights)+[a, b])
    source_weights = row_difference(row_difference(normalized_row(items[2]['source_weights']),
        a*normalized_row(items[0]['source_weights'])),b*normalized_row(items[1]['source_weights']))
    report = dict(status='exact_char0_source_quotient_target_closure',
        coefficient_field='QQ(v,N)', characteristic_zero=True,
        quotient_coordinates_checked=1319, independent_quotient_columns=columns,
        closure_coefficient_mutations_rejected=2, original_raw_target_replayed=False,
        lean_ann_proved=False, source_relations_kernel_bound=False, full_inverse_formed=False,
        inputs=[origin(p) for p in paths], seconds=time.perf_counter()-started)
    publish(CLOSURE, dict(raw_target_weights=weights, source_weights=source_weights,
        selected_source_rows=items[0]['selected_source_rows'], quotient_weights=vector(F, [a,b])), report)


def readback(started):
    destination = CLOSURE.with_name(CLOSURE.stem+'_readback.json')
    if destination.exists():
        raise ValueError('preserve existing original-row readback')
    cert, source = saved(CLOSURE), saved(SOURCE)
    if cert['report']['coefficient_field'] != 'QQ(v,N)':
        raise ArithmeticError('wrong replay coefficient field')
    F = cert['raw_target_weights'].base_ring()
    paths = [raw_path(i) for i in range(10)]
    target = saved(paths[-1])
    check_raw(target, 9)
    residual = normalized_row(target['row'])
    mutations = 0
    for offset, (path, weight) in enumerate(zip(paths[:9], cert['raw_target_weights'])):
        item = saved(path)
        check_raw(item, offset)
        if weight:
            residual = row_difference(residual,normalize_fraction_units(weight)*normalized_row(item['row']))
            mutations += int(any(item['row']))
    if (len(cert['raw_target_weights']) != 9
            or cert['selected_source_rows'] != source['report']['selected_rows']):
        raise ArithmeticError('incorrect original target/source binding')
    selected = dict(zip(cert['selected_source_rows'], cert['source_weights']))
    contribution = [F.zero() for _ in range(1319)]
    for (i,j), value in source['source_rows'].dict().items():
        weight = selected.get(i, F.zero())
        if weight and value:
            contribution[j] = normalize_fraction_units(contribution[j]+normalize_fraction_units(weight)*normalize_fraction_units(F(value)))
    residual = row_difference(residual,vector(F, contribution))
    if any(residual) or not mutations:
        raise ArithmeticError('original raw target/source replay fails')
    report = dict(status='independent_char0_original_target_source_replay_passed',
        coefficient_field='QQ(v,N)', characteristic_zero=True, coordinates_checked=1319,
        original_raw_target_replayed=True, raw_scalar_contents_retained=True,
        detectable_target_weight_mutations=mutations, elimination_histories_used=False,
        lean_ann_proved=False, source_relations_kernel_bound=False,
        inputs=[origin(p) for p in [CLOSURE, SOURCE]+paths], seconds=time.perf_counter()-started)
    destination.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--solve', type=int, choices=[7,8,9])
    group.add_argument('--closure', action='store_true')
    group.add_argument('--readback', action='store_true')
    args = parser.parse_args()
    started = time.perf_counter()
    if args.solve is not None:
        solve(args.solve, started)
    elif args.closure:
        close(started)
    else:
        readback(started)


if __name__ == '__main__':
    main()
