"""Project one full-parameter target against seven source-free directions.

Row scaling reduces the 7x7 solve, but original raw scalars are restored in
both the saved weights and the full residual. No sampled zero is discarded.
Run one offset through memory_guard after full-parameter raw rows exist.
"""
import argparse
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT/'aj/bench')]
from sage.all import load, matrix, vector
from certificate_811_integrated_augmented_source_relations import origin
from monic_fraction_units import normalize_fraction_units as norm
from literal_serialization_equal import atomic_literal_save
from certificate_811_target_source_sparse_solve import validate_origins

OUT = ROOT/'out/holonomic_source/parallel_811'


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--offset', type=int, choices=[7,8,9], required=True)
    args = ap.parse_args()
    started = time.perf_counter()
    destination = OUT/('actual_raw9_source_projected_target_char0_offset'+str(args.offset)+'.sobj')
    if destination.exists() or destination.with_suffix('.json').exists():
        raise ValueError('preserve existing characteristic-zero projection')
    source_path = OUT/'actual_raw9_symbolic_source_projection_minor_char0.sobj'
    source = load(str(source_path))
    validate_origins(source['report'], origin)
    support = {j for (i,j), value in source['source_rows'].dict().items() if value}
    free = [j for j in range(1319) if j not in support]
    selection_path = OUT/'actual_raw9_source_free_target_columns.json'
    selection = json.loads(selection_path.read_text())
    columns = selection['candidate_companion_columns']
    if free != selection['source_free_columns'] or len(columns) != 7 or any(j not in free for j in columns):
        raise ArithmeticError('source-free selector fails exact source readback')
    inputs = [origin(source_path), origin(selection_path)]
    rows = []
    for offset in [*range(7), args.offset]:
        path = OUT/('actual_raw9_raw_target_char0_offset'+str(offset)+'.sobj')
        data = load(str(path))
        validate_origins(data['report'], origin)
        if data['report']['coefficient_field'] != 'QQ(v,N)' or data['report']['raw_content_divided']:
            raise ArithmeticError('expected unchanged characteristic-zero target')
        rows.append(data['row'].apply_map(norm))
        inputs.append(origin(path))
    F = rows[0].base_ring()
    if any(row.base_ring() != F for row in rows):
        raise ArithmeticError('target coefficient fields differ')
    scalars = [next((row[j] for j in columns if row[j]), None) for row in rows]
    if any(s is None for s in scalars):
        raise ArithmeticError('source-free target direction vanished')
    B = matrix(F, [[norm(row[j]/scalars[i]) for j in columns] for i,row in enumerate(rows[:7])])
    target = vector(F, [norm(rows[-1][j]/scalars[-1]) for j in columns])
    print(json.dumps(dict(stage='char0_normalized_seven_direction_solve',
        offset=args.offset, seconds=time.perf_counter()-started)), flush=True)
    inverse = B.inverse().apply_map(norm)
    if B*inverse != matrix.identity(F,7):
        raise ArithmeticError('exact source-free minor inverse failed')
    normalized = target*inverse
    weights = vector(F, [norm(scalars[-1]*normalized[i]/scalars[i]) for i in range(7)])
    residual = rows[-1]
    for weight,row in zip(weights,rows[:7]):
        residual=vector(F,[norm(a-weight*b) for a,b in zip(residual,row)])
    if any(residual[j] for j in free):
        raise ArithmeticError('characteristic-zero source-free projection fails')
    mutated=residual-rows[0]
    if not any(mutated[j] for j in free):
        raise ArithmeticError('weight mutation cannot be detected')
    report = dict(status='exact_char0_source_free_target_projection', offset=args.offset,
        coefficient_field='QQ(v,N)', source_free_coordinates_checked=len(free),
        full_coordinates_retained=1319, raw_scalar_contents_restored=True,
        coefficient_mutations_rejected=1, nonzero=sum(bool(f) for f in residual),
        characteristic_zero=True, symbolic_target_closure_proved=False,
        ann_all_proved=False, inputs=inputs, seconds=time.perf_counter()-started)
    report['save_replay']='literal_numerators_denominators'
    report['scalar_units']='monic_denominator'
    atomic_literal_save(destination, dict(row=residual, raw_base_weights=weights,
        source_free_columns=free, report=report))
    report['artifact'] = origin(destination)
    destination.with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report), flush=True)


if __name__ == '__main__':
    main()
