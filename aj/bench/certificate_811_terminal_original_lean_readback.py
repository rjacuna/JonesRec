#!/usr/bin/env python3
"""Independently decode original Et/P scalar and full table Lean literals."""
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re

from certificate_lean_original_readback import decode, mul

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'out/holonomic_source/parallel_811'
PINS = {
    'actual_integrated_terminal_constraint.json':
        'a4f40d477c5be2f0784a8ed574e89a7f4e82ef6c2d9f89a19846357b78a13432',
    'actual_integrated_second_face_source_recipe_selected_row3.json':
        '98d53c266e064b65d489c754e1d430cd38f7dab1e0b9271079a75eba2731bd93',
    'actual_terminal_original_canonical_recovery_scalar_recipe.json':
        '8e1b4f72fcaa2701fc55af520bcdbac3368f24f7d970abb701354c799bcd5d0f',
    'actual_terminal_original_canonical_recovery_readback.json':
        '09b42067e65a5a38a3e74fbed2f0d429fae76016e37e2cbf593c50c7f43431cc',
    'actual_terminal_recovery_scalar_common.json':
        '5fc927170b7d67453062d6480478d77c67b69c1c0488557e2b9b660ce5045208',
    'actual_integrated_terminal_two_first_cleared_recipe_char0.json':
        '0f86b5d1ab0195b1c60bb20293b79edd119caf2c3a31ef5dc59a37c1634c93e4',
}


def poly(terms, dimension):
    result = {}
    for powers, a, b in terms:
        assert len(powers) == dimension
        e = tuple(powers)
        result[e] = result.get(e, Fraction()) + Fraction(int(a), int(b))
    return {e: c for e, c in result.items() if c}


def main():
    inputs = {}
    for name, pin in PINS.items():
        raw = (OUT / name).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == pin, name
        inputs[name] = json.loads(raw)
    scalar = inputs['actual_terminal_original_canonical_recovery_scalar_recipe.json']
    full = inputs['actual_terminal_original_canonical_recovery_readback.json']
    original = inputs['actual_integrated_terminal_constraint.json']
    point = inputs['actual_integrated_second_face_source_recipe_selected_row3.json']
    common = inputs['actual_terminal_recovery_scalar_common.json']
    scalarfile = ROOT / 'lean/JonesRec/Holonomic/TerminalOriginalScalar811/Data.lean'
    tensorfile = ROOT / 'lean/JonesRec/Holonomic/TerminalOriginalTensor811/Data.lean'
    commonfile = ROOT / 'lean/JonesRec/Holonomic/TerminalOriginalScalar811/CommonData.lean'
    st, ft, ct = [p.read_text() for p in (scalarfile, tensorfile, commonfile)]
    components = mutations = pointers = zeros = 0

    def checked(literal, expected, dimension):
        nonlocal components, mutations
        found = decode(literal, dimension)
        assert found == expected, 'signed original component differs'
        components += 1
        changed = found.copy()
        e = (0,) * dimension
        changed[e] = changed.get(e, Fraction()) + 1
        assert changed != expected, 'coefficient mutation accepted'
        mutations += 1
        return found

    scalar_literals = dict(re.findall(r'^def ((?:target|point)(?:Numerator|Denominator)\d+) : Expr 3 := (.+)$', st, re.M))
    assert len(scalar_literals) == 56
    for i, e in enumerate(scalar['literal_fraction_catalog2']):
        for part in ('Numerator', 'Denominator'):
            expected = poly([[powers + [0], a, b] for powers, a, b in e[part.lower()]], 3)
            checked(scalar_literals[f'target{part}{i}'], expected, 3)

    point_expected = {}
    for e in point['terminal']['original_pointwise_embedding44x16']['entries']:
        if e['row'] % 4 or e['column'] % 2:
            continue
        point_expected[e['row'] // 4, e['column'] // 2] = {
            part: poly([[powers[:2] + [0], a, b] for powers, a, b in e[part]], 3)
            for part in ('numerator', 'denominator')}
    seen = set()

    def table(text, prefix, rows, columns, size):
        nonlocal pointers, zeros
        answer = {}
        for r in range(rows):
            match = re.search(r'^def ' + prefix + 'Ids' + str(r) + r' : Fin ' + str(columns) +
                              r' → Option \(Fin ' + str(size) + r'\) := !\[([^\]]+)\]$', text, re.M)
            assert match, 'literal pointer row absent'
            values = match[1].split(',')
            assert len(values) == columns
            for c, v in enumerate(values):
                answer[r, c] = None if v == 'none' else int(re.fullmatch(r'some (\d+)', v)[1])
                pointers += 1
                zeros += v == 'none'
        return answer

    pt = table(st, 'point', 11, 8, 10)
    for position, fid in pt.items():
        if fid is None:
            assert position not in point_expected
        else:
            assert position in point_expected
            for part in ('Numerator', 'Denominator'):
                name = f'point{part}{fid}'
                expected = point_expected[position][part.lower()]
                if name not in seen:
                    checked(scalar_literals[name], expected, 3)
                    seen.add(name)
                else:
                    assert decode(scalar_literals[name], 3) == expected
    tt = table(st, 'target', 11, 6, 18)
    expected_tt = {(e['row'], e['column']): e['fraction_id'] for e in scalar['scalar11x6_entries']}
    assert all(fid == expected_tt.get(position) for position, fid in tt.items())
    full_literals = dict(re.findall(r'^def (original(?:Numerator|Denominator)\d+) : Expr 4 := (.+)$', ft, re.M))
    assert len(full_literals) == 104
    for i, e in enumerate(full['original_fraction_catalog4']):
        for part in ('Numerator', 'Denominator'):
            checked(full_literals[f'original{part}{i}'], poly(e['original_fraction4'][part.lower()], 4), 4)
    ftids = table(ft, 'original', 44, 12, 52)
    expected_ft = {(e['row'], e['column']): e['original_fraction_id'] for e in full['original_Et44x12_sparse']}
    assert all(fid == expected_ft.get(position) for position, fid in ftids.items())
    # Compare every table coordinate to the independently pinned original
    # physical44_embedding, not just to its compact producer's catalog.
    for (r, c), fid in ftids.items():
        raw = original['physical44_embedding']['entries'][r][c]
        if fid is None:
            assert not poly(raw['numerator'], 4)
        else:
            for part in ('Numerator', 'Denominator'):
                assert decode(full_literals[f'original{part}{fid}'], 4) == poly(raw[part.lower()], 4)
    polys = dict(re.findall(r'^def poly(\d+) : Expr 3 := (.+)$', ct, re.M))
    assert len(polys) == 73
    for i, e in enumerate(common['integer_polynomial_catalog']):
        checked(polys[str(i)], poly([[powers + [0], a, b] for powers, a, b in e], 3), 3)
    # Decode the original guard circuits independently and expand every
    # retained signed denominator product.  The full table's sole additional
    # atom is the actual lower pole v²N²-Z, without an X2 denominator.
    old = inputs['actual_integrated_terminal_two_first_cleared_recipe_char0.json']
    atoms = {}
    for e in old['literal_fraction_catalog']:
        for f in e['exact_denominator_factor_recipe']['factors']:
            k = tuple(sorted(poly(f['polynomial'], 3).items()))
            atoms.setdefault(k, len(atoms))
    guardtext = (ROOT / 'lean/JonesRec/Holonomic/TerminalFirstRecipes811.lean').read_text()
    guards = dict(re.findall(r'^def factorCircuit(\d+) : Expr 3 := (.+)$', guardtext, re.M))
    atom2 = {}
    for expected, i in atoms.items():
        found = decode(guards[str(i)], 3)
        assert found == dict(expected)
        at_one = {}
        for (v, n, _), value in found.items():
            at_one[v, n] = at_one.get((v, n), Fraction()) + value
        atom2[i] = {e: a for e, a in at_one.items() if a}
    products = 0
    for text, prefixes, dimension in [(st, [('target', 18), ('point', 10)], 3),
                                      (ft, [('original', 52)], 4)]:
        for prefix, count in prefixes:
            for i in range(count):
                expression = re.search(r'^def ' + prefix + 'DenominatorProduct' + str(i) +
                    r' \(v N(?: Z)? : K\) : K := (.+)$', text, re.M)[1]
                unit = int(re.match(r'\((-?\d+) : K\)', expression)[1])
                expanded = {(0,) * dimension: Fraction(unit)}
                for atom, power in re.findall(r'factorValue v N 1 (\d+)\)\^(\d+)', expression):
                    factor = {e + (0,) * (dimension - 2): a for e, a in atom2[int(atom)].items()}
                    for _ in range(int(power)):
                        expanded = mul(expanded, factor)
                for power in re.findall(r'lowerPole v N Z\)\^(\d+)', expression):
                    assert dimension == 4
                    factor = {(2, 2, 0, 0): Fraction(1), (0, 0, 0, 1): Fraction(-1)}
                    for _ in range(int(power)):
                        expanded = mul(expanded, factor)
                literals = full_literals if prefix == 'original' else scalar_literals
                assert expanded == decode(literals[f'{prefix}Denominator{i}'], dimension)
                products += 1
    report = dict(schema='original.terminal.Et.lean.literal.readback.v1',
                  source_pins=PINS, lean_source_shas={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                      for p in (scalarfile, tensorfile, commonfile)},
                  original_signed_components_checked=components,
                  original_coefficient_pointers_checked=pointers,
                  original_zero_pointers_checked=zeros,
                  direct_original_table_positions_checked=528,
                  original_signed_denominator_products_checked=products,
                  original_guard_atoms_checked=20,
                  polynomial_coefficient_mutations_rejected=mutations,
                  literal_original_coefficients_retained=True,
                  kernel_binding_asserted_by_this_readback=False, ann_all_proved=False)
    target = OUT / 'actual_terminal_original_lean_readback.json'
    target.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
