"""Solve one full target residual using checkpointed sparse source elimination.

No inverse is formed. The solution is checked against the original source
minor, then retained with its full 1319-coordinate residual. This is an exact
GF(1000003)(N) calculation, not a characteristic-zero or Lean Ann proof.
"""
import argparse
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'out/holonomic_source/parallel_811'


def solve_from_history(pivots, target, zero, normalize=None):
    """Return coefficients in original row order, not echelon row order."""
    work = dict(enumerate(target))
    if normalize is None:normalize=lambda value:value
    coefficients = [zero for _ in target]
    for pivot in pivots:
        weight = normalize(work.pop(pivot['column'], zero) / pivot['value'])
        coefficients[pivot['row']] = weight
        if weight:
            for column, value in pivot['tail'].items():
                work[column] = normalize(work.get(column, zero) - weight * value)
    if any(work.values()):
        raise ArithmeticError('target has coordinates outside the pivot span')
    for pivot in reversed(pivots):
        weight = coefficients[pivot['row']]
        if weight:
            for row, factor in pivot['history']:
                coefficients[row] = normalize(coefficients[row] - weight * factor)
    return coefficients


def validate_origins(report, origin):
    for item in report['inputs']:
        if origin(Path(item['path'])) != item:
            raise ArithmeticError('source input changed: ' + item['path'])


def self_test():
    """Replay a permuted three-row system with two dependent history levels."""
    from fractions import Fraction as Q
    pivots = [
        dict(row=2, column=1, value=Q(5), tail={0: Q(6), 2: Q(9)}, history=[]),
        dict(row=1, column=2, value=Q(-2, 5), tail={0: Q(2, 5)}, history=[(2, Q(3, 5))]),
        dict(row=0, column=0, value=Q(2), tail={}, history=[(2, Q(1, 5)), (1, Q(-3))]),
    ]
    original = [[2, 1, 3, 11], [4, 3, 5, 13], [6, 5, 9, 17]]
    for expected in [[Q(7), Q(-2), Q(3)], [Q(0)] * 3, [Q(1, 3), Q(2, 7), Q(-5, 11)]]:
        full_target = [sum(expected[i] * original[i][j] for i in range(3)) for j in range(4)]
        actual = solve_from_history(pivots, full_target[:3], Q(0))
        if actual != expected:
            raise ArithmeticError('permuted history solve differs from known original coefficients')
        if [sum(actual[i] * original[i][j] for i in range(3)) for j in range(4)] != full_target:
            raise ArithmeticError('original full-row replay failed')
    corrupted = [dict(p) for p in pivots]
    corrupted[2]['history'] = [(2, Q(1, 5)), (1, Q(-2))]
    coefficients = solve_from_history(corrupted, [Q(24), Q(16), Q(38)], Q(0))
    if [sum(coefficients[i] * original[i][j] for i in range(3)) for j in range(3)] == [24, 16, 38]:
        raise ArithmeticError('history mutation escaped original-row replay')
    print(json.dumps(dict(status='sparse_history_original_row_replay_passed', cases=3, mutations_rejected=1)))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--offset', type=int, choices=[7, 8, 9])
    ap.add_argument('--self-test', action='store_true')
    args = ap.parse_args()
    if args.self_test:
        self_test()
        return
    if args.offset is None:
        ap.error('--offset is required unless --self-test is selected')
    sys.path[:0] = [str(ROOT / 'aj/bench')]
    from sage.all import GF, load, vector
    from certificate_811_integrated_augmented_source_relations import origin, atomic_save
    started = time.perf_counter()
    stem = 'actual_raw9_source_sparse_solved_offset' + str(args.offset)
    destination = OUT / (stem + '.sobj')
    if destination.exists() or destination.with_suffix('.json').exists():
        raise ValueError('preserve existing solve artifact')
    echelon_path = OUT / 'actual_raw9_source_sparse_elimination_step239.sobj'
    source_path = OUT / 'actual_raw9_symbolic_source_projection_minor_char0.sobj'
    residual_path = OUT / ('actual_raw9_source_projected_target_residual_offset' + str(args.offset) + '.sobj')
    state = load(str(echelon_path))
    data = load(str(source_path))
    residual = load(str(residual_path))
    validate_origins(state['report'], origin)
    validate_origins(data['report'], origin)
    validate_origins(residual['report'], origin)
    if state['report']['end'] != 239 or len(state['pivots']) != 239 or state['rows']:
        raise ArithmeticError('source elimination is incomplete')
    row = residual['row']
    F = row.base_ring()
    P = F.ring()
    fp = GF(1000003)
    N = P.gen()
    def specialize(f):
        num = f.numerator().change_ring(fp)(fp(4), N)
        den = f.denominator().change_ring(fp)(fp(4), N)
        if not den:
            raise ArithmeticError('symbolic source specialization pole')
        return F(num) / F(den)
    columns = data['report']['pivot_columns']
    coefficients = vector(F, solve_from_history(state['pivots'], [row[j] for j in columns], F.zero()))
    # Independent original-row replay; do not infer this from elimination history.
    replay = [F.zero() for _ in range(1319)]
    source = data['selected_rows']
    for (i, j), value in source.dict().items():
        if coefficients[i] and value:
            replay[j] += coefficients[i] * specialize(value)
    remainder = row - vector(F, replay)
    if any(remainder[j] for j in columns):
        raise ArithmeticError('original source minor replay failed')
    projection_path = OUT / 'actual_raw9_source_free_target_projection.sobj'
    projection = load(str(projection_path))
    if any(remainder[j] for j in projection['source_free_columns']):
        raise ArithmeticError('source-free coordinates changed during source subtraction')
    # Deliberately corrupt a nonzero coefficient and require original-row rejection.
    mutation_row = next(i for i, c in enumerate(coefficients) if c)
    mutation_detected = False
    for j in columns:
        delta = specialize(source[mutation_row, j])
        if delta and row[j] - (replay[j] + delta):
            mutation_detected = True
            break
    if not mutation_detected:
        raise ArithmeticError('coefficient mutation was not detected by original minor')
    report = dict(status='exact_sparse_source_solve_with_full_remainder', offset=args.offset,
        coefficient_field='GF(1000003)(N)', characteristic_zero=False,
        original_minor_coordinates_checked=len(columns), full_coordinates_retained=1319,
        source_free_coordinates_checked=len(projection['source_free_columns']),
        coefficient_mutations_rejected=1, nonzero=int(sum(bool(f) for f in remainder)),
        full_inverse_formed=False, symbolic_target_closure_proved=False,
        inputs=[origin(p) for p in [echelon_path, source_path, residual_path, projection_path]],
        seconds=time.perf_counter() - started)
    atomic_save(destination, dict(source_weights=coefficients, row=remainder,
        raw_base_weights=residual['raw_base_weights'],
        selected_source_rows=data['report']['selected_rows'], report=report))
    report['artifact'] = origin(destination)
    destination.with_suffix('.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k: v for k, v in report.items() if k != 'inputs'}), flush=True)


if __name__ == '__main__':
    main()
