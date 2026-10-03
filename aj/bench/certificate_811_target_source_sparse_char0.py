"""Bounded exact QQ(v,N) source elimination with sampled pivot order only.

The source matrix is never specialized or inverted. Every exact nonzero
entry is retained, even when its chosen finite-field sample is zero.
Checkpoints retain original-row histories for exact target vector solves.
"""
import argparse
import json
import sys
import time
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / 'aj/bench')]
from sage.all import GF, load
from certificate_811_integrated_augmented_source_relations import origin, atomic_save
from certificate_811_target_source_sparse_solve import validate_origins
OUT = ROOT / 'out/holonomic_source/parallel_811'


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--start', type=int, default=0)
    ap.add_argument('--count', type=int, default=16)
    ap.add_argument('--literal-save-replay', action='store_true',
        help='compare saved numerator/denominator representations without cross multiplication')
    ap.add_argument('--monic-units', action='store_true',
        help='normalize denominator scalar units after each coefficient operation')
    args = ap.parse_args()
    if args.start < 0 or not 1 <= args.count <= 16 or args.start + args.count > 239:
        raise ValueError('invalid bounded exact elimination range')
    started = time.perf_counter()
    end = args.start + args.count
    destination = OUT / ('actual_raw9_source_sparse_char0_step' + str(end) + '.sobj')
    if destination.exists() or destination.with_suffix('.json').exists():
        raise ValueError('preserve existing rational-function checkpoint')
    plan_path = OUT / 'actual_raw9_source_sparse_elimination_plan.json'
    plan = json.loads(plan_path.read_text())
    if args.start:
        previous = OUT / ('actual_raw9_source_sparse_char0_step' + str(args.start) + '.sobj')
        state = load(str(previous))
        validate_origins(state['report'], origin)
        if state['report']['end'] != args.start:
            raise ArithmeticError('wrong predecessor checkpoint')
        inputs = state['report']['inputs'] + [origin(previous)]
    else:
        source_path = OUT / 'actual_raw9_symbolic_source_projection_minor_char0.sobj'
        source = load(str(source_path))
        validate_origins(source['report'], origin)
        A = source['minor']
        rows = {i: {} for i in range(239)}
        for (i, j), value in A.dict().items():
            if value:
                rows[int(i)][int(j)] = value
        state = dict(rows=rows, pivots=[], histories={i: [] for i in range(239)})
        inputs = [origin(source_path), origin(plan_path)]
    fp = GF(1000003)
    rows, pivots, histories = state['rows'], state['pivots'], state['histories']
    if args.monic_units:
        from monic_fraction_units import normalize_fraction_units
        normalize = normalize_fraction_units
        for row in rows.values():
            for j,value in row.items():row[j]=normalize(value)
        for pivot in pivots:
            pivot['value']=normalize(pivot['value'])
            for j,value in pivot['tail'].items():pivot['tail'][j]=normalize(value)
        seen_histories=set()
        for history in list(histories.values())+[pivot['history'] for pivot in pivots]:
            if id(history) in seen_histories:continue
            seen_histories.add(id(history))
            for i,(source,factor) in enumerate(history):history[i]=(source,normalize(factor))
    else:
        normalize = lambda value:value
    updates = 0
    for index in range(args.start, end):
        step = plan['pivots'][index]
        i, j = step['row'], step['column']
        row = rows.pop(i)
        value = row.pop(j, None)
        if not value:
            raise ArithmeticError('chosen pivot is identically zero over QQ(v,N)')
        denominator = value.denominator().change_ring(fp)(4, 16)
        if not denominator or int(value.numerator().change_ring(fp)(4, 16) / denominator) != step['pivot']:
            raise ArithmeticError('exact rational pivot fails independent sampled plan')
        pivots.append(dict(row=i, column=j, value=value, tail=row, history=histories[i]))
        for k, other in rows.items():
            coefficient = other.pop(j, 0)
            if not coefficient:
                continue
            factor = normalize(coefficient / value)
            histories[k].append((i, factor))
            for column, entry in row.items():
                result = normalize(other.get(column, 0) - factor * entry)
                updates += 1
                if result:
                    other[column] = result
                else:
                    other.pop(column, None)
        print(json.dumps(dict(stage='exact_rational_source_pivot', completed=index + 1,
            remaining_nonzero=sum(map(len, rows.values())), seconds=time.perf_counter() - started)), flush=True)
    report = dict(status='exact_rational_sparse_source_elimination_checkpoint', start=args.start, end=end,
        coefficient_field='QQ(v,N)', characteristic_zero=True, total_pivots=239,
        remaining_nonzero=sum(map(len, rows.values())), symbolic_scalar_updates=updates,
        sampled_zeros_discarded=False, full_inverse_formed=False,
        source_relations_kernel_bound=False, symbolic_target_closure_proved=False,
        save_replay='literal_numerators_denominators' if args.literal_save_replay else 'sage_equality',
        scalar_units='monic_denominator' if args.monic_units else 'sage_default',
        inputs=inputs, seconds=time.perf_counter() - started)
    state['report'] = report
    if args.literal_save_replay:
        from sage.all import save
        from literal_serialization_equal import literal_equal
        temporary = destination.with_name(destination.stem+
            '_literal_from'+str(args.start)+('_monic' if args.monic_units else '')+'_writing.sobj')
        if temporary.exists():
            raise ValueError('preserve previous literal source checkpoint attempt')
        print(json.dumps(dict(stage='literal_checkpoint_save_begin', end=end,
            seconds=time.perf_counter()-started)), flush=True)
        save(state, str(temporary))
        print(json.dumps(dict(stage='literal_checkpoint_reload_begin', end=end,
            seconds=time.perf_counter()-started)), flush=True)
        restored = load(str(temporary))
        print(json.dumps(dict(stage='literal_checkpoint_compare_begin', end=end,
            seconds=time.perf_counter()-started)), flush=True)
        if not literal_equal(restored, state):
            raise ArithmeticError('literal source checkpoint save/load differs')
        print(json.dumps(dict(stage='literal_checkpoint_compare_passed', end=end,
            seconds=time.perf_counter()-started)), flush=True)
        temporary.replace(destination)
    else:
        atomic_save(destination, state)
    report['artifact'] = origin(destination)
    destination.with_suffix('.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k: v for k, v in report.items() if k != 'inputs'}), flush=True)


if __name__ == '__main__':
    main()
