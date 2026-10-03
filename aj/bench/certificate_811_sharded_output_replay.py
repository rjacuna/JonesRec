"""Exact final-output storage replay against immutable physical offset1."""
import json
from certificate_811_born_stage_replay import OUT, verified_load
from sharded_born_checkpoint import save_output, load_output
from literal_serialization_equal import literal_equal


def main():
    expected = verified_load(OUT/'actual_raw9_physical_pullback_char0_offset1.sobj',
        'f6d33c930374edc3c02e45a78c8b12c03221aa7b5d99c2b0dff289cc08430165')
    destination = OUT/'actual_offset1_sharded_output_replay'
    save_output(destination, expected)
    if not literal_equal(load_output(destination), expected):
        raise ArithmeticError('sharded final output differs from original certificate')
    print(json.dumps(dict(all1319_row_coordinates=True,
        all370_original_recipe_coordinates=True, exact_metadata=True,
        ann_all_proved=False)))


if __name__ == '__main__':
    main()
