"""Independent rational sparse-polynomial readback of the split first defect.

Uses Python Fraction dictionaries, not Sage or the producer's arithmetic.
The optional mutation audit changes every retained difference coordinate.
"""
import argparse
import copy
import hashlib
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'out/holonomic_source/parallel_811'
ORIGINAL = OUT / 'actual_integrated_terminal_two_first_cleared_recipe_char0.json'
PIN = '0f86b5d1ab0195b1c60bb20293b79edd119caf2c3a31ef5dc59a37c1634c93e4'
RECIPE = OUT / 'actual_integrated_terminal_first_difference4_recipe_char0.json'
RECIPE_PIN = 'b87870687210acb31b3e343a854c19f6b0a8e6e9964c2a0f5bc3ca507a95f124'
COMMON = OUT / 'actual_integrated_terminal_first_difference4_common_char0.json'
COMMON_PIN = '91d67434c797044b14bd9fd8a472af25ebf0b905a607acc943bc4775582a90e1'
ZERO = (0, 0, 0)


def polynomial(records):
    result = {}
    for powers, numerator, denominator in records:
        powers = tuple(powers)
        if len(powers) != 3 or any(type(x) is not int or x < 0 for x in powers):
            raise ValueError('invalid polynomial powers')
        value = Fraction(int(numerator), int(denominator))
        if not value or powers in result:
            raise ValueError('zero or duplicate polynomial coefficient')
        result[powers] = value
    return result


def add(a, b, scale=1):
    result = dict(a)
    for e, c in b.items():
        result[e] = result.get(e, Fraction(0)) + scale * c
        if not result[e]:
            del result[e]
    return result


def mul(a, b):
    result = {}
    for x, cx in a.items():
        for y, cy in b.items():
            e = tuple(i + j for i, j in zip(x, y))
            result[e] = result.get(e, Fraction(0)) + cx * cy
    return {e: c for e, c in result.items() if c}


def quotient(a, b):
    if not b:
        raise ValueError('zero denominator')
    lead = max(b)
    coefficient = b[lead]
    remaining, result = dict(a), {}
    while remaining:
        top = max(remaining)
        powers = tuple(x - y for x, y in zip(top, lead))
        if min(powers) < 0:
            raise ValueError('polynomial division has a remainder')
        value = remaining[top] / coefficient
        result[powers] = result.get(powers, Fraction(0)) + value
        remaining = add(remaining, mul({powers: value}, b), -1)
    return {e: c for e, c in result.items() if c}


def factor_readback(record, expected):
    unit = Fraction(int(record['unit_numerator']), int(record['unit_denominator']))
    result = {ZERO: unit} if unit else {}
    for f in record['factors']:
        multiplicity = f['multiplicity']
        if type(multiplicity) is not int or multiplicity <= 0:
            raise ValueError('invalid factor multiplicity')
        a = polynomial(f['polynomial'])
        for _ in range(multiplicity):
            result = mul(result, a)
    if result != expected:
        raise ValueError('literal signed factor binding fails')


def same_fraction(a, b, expected):
    ea, eb = expected
    if mul(a, eb) != mul(ea, b):
        raise ValueError('reduced product does not equal original raw multiplication')


def cleared_check(raw, expected, rec):
    common = polynomial(rec['common_denominator'])
    factor_readback(rec['exact_signed_common_denominator_factor_recipe'], common)
    numerator = {}
    for sign, a, b in raw:
        numerator = add(numerator, mul(a, quotient(common, b)), sign)
    ea, eb = expected
    if numerator != mul(ea, quotient(common, eb)):
        raise ValueError('retained original-pair clearing fails')
    if len(common) != rec['common_denominator_monomials'] or len(numerator) != rec['cleared_numerator_monomials']:
        raise ValueError('clearing monomial count differs')


def audit(original, recipe):
    if recipe['variables'] != ['v', 'N', 'X1']:
        raise ValueError('wrong variable order')
    if recipe['sources'][0]['sha256'] != PIN:
        raise ValueError('wrong original71 provenance')
    if [row['scalar_constraint_row'] for row in recipe['rows']] != [0, 1]:
        raise ValueError('both scalar source rows must be retained')
    old = [(polynomial(e['numerator']), polynomial(e['denominator']))
           for e in original['literal_fraction_catalog']]
    new = [(polynomial(e['numerator']), polynomial(e['denominator']))
           for e in recipe['literal_reduced_fraction_catalog']]
    for e, (a, b) in zip(recipe['literal_reduced_fraction_catalog'], new):
        if not b:
            raise ValueError('zero reduced denominator')
        factor_readback(e['exact_signed_numerator_factor_recipe'], a)
        factor_readback(e['exact_signed_denominator_factor_recipe'], b)
    U = {(e['row'], e['column']): e['fraction_id']
         for e in original['canceled_unweighted_pair4x4']['entries']}
    E = {(e['row'], e['column']): e['fraction_id']
         for e in original['actual_negative_terminal_embedding4x2']['entries']}
    products = 0
    for row in recipe['rows']:
        r = row['scalar_constraint_row']
        oldrow = original['scalar_first_primitive_rows'][r]
        b = {e['column']: e['fraction_id'] for e in oldrow['physical_flux4']}
        c = {e['column']: e['fraction_id'] for e in oldrow['canceled_divided_shifted_flux4']}
        target = {e['column']: e['fraction_id'] for e in oldrow['actual_effective_first_constraint_integrand2']}
        differences = {}
        for coordinate in row['differences4']:
            z = coordinate['coordinate']
            raw, expected_terms = [], []
            for i, cfid in c.items():
                if (i, z) not in U:
                    continue
                ufid = U[i, z]
                ca, cb = old[cfid]
                ua, ub = old[ufid]
                raw.append((-1, mul(ca, ua), mul(cb, ub)))
                expected_terms.append(dict(sign=-1, divided_flux_original_fraction_id=cfid,
                                           unweighted_pair_original_fraction_id=ufid, source_coordinate=i))
            if z in b:
                ba, bb = old[b[z]]
                raw.append((-1, ba, bb))
                expected_terms.append(dict(sign=-1, physical_flux_original_fraction_id=b[z]))
            summands = coordinate['original_summands']
            if len(summands) != len(expected_terms):
                raise ValueError('original summand count differs')
            for term, expected, (sign, a, den) in zip(summands, expected_terms, raw):
                if {k: v for k, v in term.items() if k != 'reduced_product_fraction_id'} != expected:
                    raise ValueError('original physical summand mapping differs')
                same_fraction({e: sign * value for e, value in a.items()}, den,
                              new[term['reduced_product_fraction_id']])
                products += 1
            expected = new[coordinate['difference_fraction_id']]
            cleared_check(raw, expected, coordinate)
            differences[z] = coordinate['difference_fraction_id']
        if set(differences) != set(range(4)):
            raise ValueError('four-state coordinate support incomplete')
        if [c['coordinate'] for c in row['effective_embedding2']] != [0, 1]:
            raise ValueError('both effective embedding coordinates must be retained')
        for coordinate in row['effective_embedding2']:
            z = coordinate['coordinate']
            raw, expected_terms = [], []
            for i in range(4):
                if (i, z) not in E:
                    continue
                efid = E[i, z]
                da, db = new[differences[i]]
                ea, eb = old[efid]
                raw.append((1, mul(da, ea), mul(db, eb)))
                expected_terms.append(dict(difference_coordinate=i, difference_fraction_id=differences[i],
                                           embedding_original_fraction_id=efid))
            for term, expected, (_, a, bden) in zip(coordinate['summands'], expected_terms, raw):
                if {k: v for k, v in term.items() if k != 'reduced_product_fraction_id'} != expected:
                    raise ValueError('original embedding summand mapping differs')
                same_fraction(a, bden, new[term['reduced_product_fraction_id']])
                products += 1
            if len(coordinate['summands']) != len(expected_terms):
                raise ValueError('original embedding support differs')
            if coordinate['original_target_fraction_id'] != target.get(z):
                raise ValueError('original effective target mapping differs')
            expected = old[target[z]] if z in target else ({}, {ZERO: Fraction(1)})
            same_fraction(*expected, new[coordinate['target_fraction_id']])
            cleared_check(raw, expected, coordinate)
    return dict(exact_difference_coordinates=8, exact_embedding_coordinates=4,
                exact_original_product_comparisons=products,
                exact_signed_fraction_factor_pairs=len(new), ann_all_proved=False)


def audit_common(recipe, common_recipe):
    if common_recipe['variables'] != recipe['variables'] or common_recipe['sources'][0]['sha256'] != RECIPE_PIN:
        raise ValueError('wrong common-denominator provenance')
    catalog = []
    for e in common_recipe['literal_integer_polynomial_catalog']:
        if e['id'] != len(catalog) or any(c[2] != '1' for c in e['polynomial']):
            raise ValueError('integer polynomial catalog IDs/coefficients differ')
        a = polynomial(e['polynomial'])
        if len(a) != e['monomials']:
            raise ValueError('integer polynomial monomial count differs')
        factor_readback(e['exact_signed_factor_recipe'], a)
        catalog.append(a)
    fractions = [(polynomial(e['numerator']), polynomial(e['denominator']))
                 for e in recipe['literal_reduced_fraction_catalog']]
    if [row['scalar_constraint_row'] for row in common_recipe['rows']] != [0, 1]:
        raise ValueError('both common-denominator source rows must be retained')
    quotient_products, product_comparisons, sum_comparisons = 0, 0, 0
    for row, oldrow in zip(common_recipe['rows'], recipe['rows']):
        expected_coordinates = [('difference4', c) for c in oldrow['differences4']]
        expected_coordinates += [('effective_embedding2', c) for c in oldrow['effective_embedding2']]
        if len(row['entries']) != len(expected_coordinates):
            raise ValueError('common-denominator entry count differs')
        for e, (kind, original) in zip(row['entries'], expected_coordinates):
            if e['kind'] != kind or e['coordinate'] != original['coordinate']:
                raise ValueError('common-denominator coordinate map differs')
            common = catalog[e['common_denominator_polynomial_id']]
            if common != polynomial(original['common_denominator']):
                raise ValueError('original common denominator changed')
            final_id = original['difference_fraction_id'] if kind == 'difference4' else original['target_fraction_id']
            if e['final_reduced_fraction_id'] != final_id:
                raise ValueError('final fraction pointer changed')
            fa, fb = fractions[final_id]
            fq = catalog[e['common_over_final_denominator_polynomial_id']]
            if mul(fb, fq) != common:
                raise ValueError('final denominator times quotient binding fails')
            final_numerator = mul(fa, fq)
            if final_numerator != catalog[e['cleared_final_numerator_polynomial_id']]:
                raise ValueError('final cleared numerator product binding fails')
            quotient_products += 1
            source_summands = original['original_summands'] if kind == 'difference4' else original['summands']
            if len(e['summands']) != len(source_summands):
                raise ValueError('common-denominator summand count differs')
            combined = {}
            for term, expected in zip(e['summands'], source_summands):
                fid = term['already_signed_reduced_product_fraction_id']
                if fid != expected['reduced_product_fraction_id']:
                    raise ValueError('signed product pointer differs')
                a, b = fractions[fid]
                q = catalog[term['common_over_reduced_denominator_polynomial_id']]
                if mul(b, q) != common:
                    raise ValueError('product denominator times quotient binding fails')
                cleared = mul(a, q)
                if cleared != catalog[term['cleared_product_numerator_polynomial_id']]:
                    raise ValueError('signed product numerator times quotient binding fails')
                combined = add(combined, cleared)
                quotient_products += 1
                product_comparisons += 1
            if combined != final_numerator:
                raise ValueError('sum of signed cleared numerator products differs')
            sum_comparisons += 1
    return dict(integer_polynomial_factor_bindings=len(catalog),
                exact_common_denominator_quotient_products=quotient_products,
                exact_signed_cleared_product_multiplications=product_comparisons,
                exact_signed_cleared_sum_identities=sum_comparisons)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mutations', action='store_true')
    parser.add_argument('--common', action='store_true')
    args = parser.parse_args()
    raw, oldraw = RECIPE.read_bytes(), ORIGINAL.read_bytes()
    if hashlib.sha256(raw).hexdigest() != RECIPE_PIN or hashlib.sha256(oldraw).hexdigest() != PIN:
        raise ValueError('pinned literal recipe changed')
    recipe, original = json.loads(raw), json.loads(oldraw)
    result = audit(original, recipe)
    if args.mutations:
        rejected = 0
        for row in recipe['rows']:
            for coordinate in row['differences4']:
                corrupted = copy.deepcopy(recipe)
                rec = corrupted['literal_reduced_fraction_catalog'][coordinate['difference_fraction_id']]
                if rec['numerator']:
                    a, b = int(rec['numerator'][0][1]), int(rec['numerator'][0][2])
                    rec['numerator'][0][1] = str(a + b if a + b else a + 2 * b)
                else:
                    rec['numerator'] = [[[0, 0, 0], '1', '1']]
                # Keep the mutated factor recipe valid, so the arithmetic,
                # rather than only factor replay, must detect this corruption.
                rec['exact_signed_numerator_factor_recipe'] = dict(
                    unit_numerator='1', unit_denominator='1',
                    factors=[dict(polynomial=copy.deepcopy(rec['numerator']), multiplicity=1)])
                try:
                    audit(original, corrupted)
                except ValueError:
                    rejected += 1
                else:
                    raise ValueError('difference coefficient corruption accepted')
        result['difference_coefficient_mutations_rejected'] = rejected
    if args.common:
        common_raw = COMMON.read_bytes()
        if hashlib.sha256(common_raw).hexdigest() != COMMON_PIN:
            raise ValueError('pinned integer quotient sidecar changed')
        common_recipe = json.loads(common_raw)
        result.update(audit_common(recipe, common_recipe))
        if args.mutations:
            rejected = 0
            for row in common_recipe['rows']:
                for coordinate in row['entries']:
                    corrupted = copy.deepcopy(common_recipe)
                    rec = corrupted['literal_integer_polynomial_catalog'][coordinate['common_over_final_denominator_polynomial_id']]
                    if rec['polynomial']:
                        a = int(rec['polynomial'][0][1])
                        rec['polynomial'][0][1] = str(a + 1 if a + 1 else a + 2)
                    else:
                        rec['polynomial'] = [[[0, 0, 0], '1', '1']]
                    rec['monomials'] = len(rec['polynomial'])
                    rec['exact_signed_factor_recipe'] = dict(unit_numerator='1', unit_denominator='1',
                        factors=[dict(polynomial=copy.deepcopy(rec['polynomial']), multiplicity=1)])
                    try:
                        audit_common(recipe, corrupted)
                    except ValueError:
                        rejected += 1
                    else:
                        raise ValueError('integer quotient corruption accepted')
            result['integer_quotient_coefficient_mutations_rejected'] = rejected
    print(json.dumps(result), flush=True)


if __name__ == '__main__':
    main()
