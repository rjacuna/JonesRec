#!/usr/bin/env python3
"""Read back retained original lower-boundary circuits before specialization.

Independent of the Lean circuit exporter. This provenance audit supplements
kernel factor identities; it does not prove an annihilation theorem.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

from certificate_lean_original_readback import decode, source_polynomial

ROOT = Path(__file__).resolve().parents[2]
MODULE = ROOT / 'lean/JonesRec/Holonomic/Born23LowerCancellation811.lean'
SOURCE = ROOT / 'out/holonomic_source/parallel_811/actual_integrated_born23_flux_factors.json'


def audit(text, source):
    records = source['records']
    if [r['original_record_index'] for r in records] != [15, 21, 24]:
        raise ValueError('Wrong original lower-coefficient records')
    checked = []
    for suffix, record in zip(('Zero', 'One', 'Two'), records):
        for kind, key in (('Numerator', 'numerator'), ('Denominator', 'denominator')):
            name = f'original{kind}Circuit{suffix}'
            declarations = re.findall(r'^def ' + name + r' : Expr 4 := (.*)$', text, re.M)
            if len(declarations) != 1:
                raise ValueError(f'Missing or duplicate original circuit: {name}')
            original = record['original_selected_coefficients']['12']['original'][key]
            if any(exponents[4] != 0 for exponents, _, _ in original):
                raise ValueError('Unexpected omitted X3 variable')
            if decode(declarations[0], 4) != source_polynomial(original, [0, 1, 2, 3]):
                raise ValueError(f'Original polynomial differs: {name}')
            checked.append(name)
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--self-test', action='store_true')
    args = parser.parse_args()
    raw = SOURCE.read_bytes()
    source = json.loads(raw)
    text = MODULE.read_text()
    checked = audit(text, source)
    mutation_rejections = 0
    if args.self_test:
        name = checked[0]
        declaration = re.search(r'^def ' + name + r' : Expr 4 := (.*)$', text, re.M)
        expression = declaration[1]
        for mutated in (expression.replace('(.int (1))', '(.int (2))', 1),
                        expression.replace('(.var 3)', '(.int (1))')):
            if mutated == expression:
                raise ValueError('Mutation did not change input')
            try:
                audit(text[:declaration.start(1)] + mutated + text[declaration.end(1):], source)
            except ValueError:
                mutation_rejections += 1
            else:
                raise AssertionError('Original provenance mutation accepted')
    result = {
        'schema': 'JonesRec.born23.lower.original.readback.v1',
        'module_sha256': hashlib.sha256(MODULE.read_bytes()).hexdigest(),
        'source_sha256': hashlib.sha256(raw).hexdigest(),
        'original_coefficient_index': 12,
        'checked_original_circuits': checked,
        'all_original_polynomials_match': True,
        'mutation_rejections': mutation_rejections,
        'kernel_binding_proved_by_readback': False,
        'ann_all_proved': False,
    }
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
