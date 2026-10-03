"""Replay the checkpointed pullback against saved offset-one coordinates.

Both uninterrupted and restored-stage results must match all immutable
physical-row and original-recipe coordinates. No Ann claim is made.
"""
import hashlib
import argparse
import json
import sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT/'aj'), str(ROOT/'aj/bench')]
from sage.all import vector
from certificate_811_integrated_augmented_pullback import ActualFiber, BornFiber
from bulk_flat_rational_matrix_action import BulkFlatRowAction
from normalized_rational_solve import NormalizedRowAction, right_solve
from streaming_sage_pickle import load
from literal_serialization_equal import atomic_literal_save

OUT = ROOT/'out/holonomic_source/parallel_811'


def verified_load(path, expected):
    with path.open('rb') as stream:
        if hashlib.file_digest(stream, 'sha256').hexdigest() != expected:
            raise ValueError('immutable artifact changed: '+str(path))
    return load(str(path))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sharded', action='store_true')
    args = parser.parse_args()
    cached = verified_load(OUT/'actual_raw9_parameter_fiber_char0_v_N.sobj',
        'e6388f57bb039611deee4ca910b02c173cc7c11f5bca3ad00da5ce51dc5d2930')
    expected = verified_load(OUT/'actual_raw9_physical_pullback_char0_offset1.sobj',
        'f6d33c930374edc3c02e45a78c8b12c03221aa7b5d99c2b0dff289cc08430165')
    fiber = ActualFiber.__new__(ActualFiber)
    fiber.__dict__.update(cached['fiber_fields'])
    fiber.born = BornFiber.__new__(BornFiber)
    fiber.born.__dict__.update(cached['born_fields'])
    fiber.born.o = fiber
    F = fiber.F
    fiber.row_multipliers = {fiber.K: BulkFlatRowAction(fiber.K),
        fiber.born.K: BulkFlatRowAction(fiber.born.K), F: NormalizedRowAction(F)}
    fiber.born_infinity_solver = right_solve
    stage_path = OUT/('actual_born_stage_offset1_sharded_replay' if args.sharded
                     else 'actual_born_stage_offset1_replay.sobj')
    if stage_path.exists():
        raise ValueError('preserve existing replay stage')
    if args.sharded:
        from sharded_born_checkpoint import save_state, load_state
        fiber.pullback_checkpoint = lambda state: save_state(stage_path, state,
            dict(ann_all_proved=False, physical_offset=1))
    else:
        fiber.pullback_checkpoint = lambda state: atomic_literal_save(stage_path, state)
    incoming = vector(F, 1319)
    incoming[0] = 1
    row, recipe = fiber.pullback(incoming)
    if row != expected['row']:
        raise ArithmeticError('uninterrupted physical row differs from saved offset one')
    print(json.dumps({'uninterrupted_row_coordinates': len(row)}), flush=True)
    restored = load_state(stage_path)['state'] if args.sharded else load(str(stage_path))
    if restored['incoming'] != incoming:
        raise ArithmeticError('checkpoint changed the incoming row')
    resumed_row, resumed_recipe = fiber.finish_pullback(**restored)
    if resumed_row != row:
        raise ArithmeticError('restored-stage row differs from uninterrupted result')
    coordinates = 0
    for key, value in recipe.items():
        if value != expected['recipe'][key] or resumed_recipe[key] != value:
            raise ArithmeticError('original source recipe changed: '+key)
        if key.startswith('original_'):
            coordinates += len(value)
    if args.sharded:
        from sharded_born_checkpoint import save_output, load_output
        output_path = OUT/'actual_offset1_sharded_output_replay'
        save_output(output_path, dict(row=row, recipe=recipe, report=expected['report']))
        restored_output = load_output(output_path)
        if restored_output != expected:
            raise ArithmeticError('sharded output differs from immutable original artifact')
    print(json.dumps({'scope': 'producer checkpoint/refactor replay; no Ann claim',
        'physical_row_coordinates': len(row), 'original_recipe_coordinates': coordinates,
        'uninterrupted_and_restored_equal': True}), flush=True)


if __name__ == '__main__':
    main()
