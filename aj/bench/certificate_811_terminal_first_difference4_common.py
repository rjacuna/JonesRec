"""Integer common-denominator quotients for the immutable four-state recipe.

All product numerators in the retained 31-fraction catalog already include
their signs.  These polynomial leaves enable shared-denominator assembly
without repeatedly clearing the original rational products.
"""
import hashlib
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / 'aj'), str(ROOT / 'aj/bench')]
from sage.all import QQ, PolynomialRing
from certificate_811_local import OUT
from certificate_811_terminal_first_difference4_recipe import ORIGINAL_NAME, ORIGINAL_SHA

RECIPE_NAME = 'actual_integrated_terminal_first_difference4_recipe_char0.json'
RECIPE_SHA = 'b87870687210acb31b3e343a854c19f6b0a8e6e9964c2a0f5bc3ca507a95f124'
OUTPUT_NAME = 'actual_integrated_terminal_first_difference4_common_char0.json'


def main():
    started = time.perf_counter()
    recipe_path, original_path = OUT / RECIPE_NAME, OUT / ORIGINAL_NAME
    for path, expected in [(recipe_path, RECIPE_SHA), (original_path, ORIGINAL_SHA)]:
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError('immutable input changed: ' + str(path))
    recipe = json.loads(recipe_path.read_text())
    P = PolynomialRing(QQ, recipe['variables'])

    def poly(terms):
        return P({tuple(e): QQ(a) / QQ(b) for e, a, b in terms})

    def terms(a):
        if any(c.denominator() != 1 for c in a.dict().values()):
            raise ArithmeticError('common-denominator leaf is not integral')
        return [[list(map(int, e)), str(c.numerator()), '1'] for e, c in sorted(a.dict().items())]

    catalog, ids = [], {}

    def entry(a):
        if a not in ids:
            i = len(catalog)
            ids[a] = i
            if a:
                factorization = a.factor()
                unit = QQ(factorization.unit())
                records = [dict(polynomial=terms(b), multiplicity=int(m)) for b, m in factorization]
                rebuilt = P(unit)
                for b, m in factorization:
                    rebuilt *= b ** m
            else:
                unit, records, rebuilt = QQ(0), [], P(0)
            if rebuilt != a or unit.denominator() != 1:
                raise ArithmeticError('integer signed factor recipe failed')
            catalog.append(dict(id=i, polynomial=terms(a), monomials=len(a.dict()),
                                exact_signed_factor_recipe=dict(unit_numerator=str(unit.numerator()),
                                    unit_denominator='1', factors=records)))
        return ids[a]

    fractions = [(poly(e['numerator']), poly(e['denominator']))
                 for e in recipe['literal_reduced_fraction_catalog']]
    rows, product_checks, quotient_checks = [], 0, 0

    def quotient(common, denominator):
        q, r = common.quo_rem(denominator)
        if r or denominator * q != common:
            raise ArithmeticError('exact common-denominator quotient binding failed')
        terms(q)
        return q

    for row in recipe['rows']:
        entries = []
        for kind, key in [('difference4', 'differences4'), ('effective_embedding2', 'effective_embedding2')]:
            for coordinate in row[key]:
                common = poly(coordinate['common_denominator'])
                target_id = coordinate['difference_fraction_id'] if kind == 'difference4' else coordinate['target_fraction_id']
                ta, tb = fractions[target_id]
                tq = quotient(common, tb)
                target_cleared = ta * tq
                combined = P(0)
                summands = []
                source_summands = coordinate['original_summands'] if kind == 'difference4' else coordinate['summands']
                for term in source_summands:
                    fid = term['reduced_product_fraction_id']
                    a, b = fractions[fid]
                    q = quotient(common, b)
                    numerator = a * q
                    combined += numerator
                    summands.append(dict(already_signed_reduced_product_fraction_id=fid,
                                         common_over_reduced_denominator_polynomial_id=entry(q),
                                         exact_denominator_times_quotient_equals_common=True,
                                         cleared_product_numerator_polynomial_id=entry(numerator)))
                    quotient_checks += 1
                    product_checks += 1
                if combined != target_cleared:
                    raise ArithmeticError('integer cleared sum identity failed')
                quotient_checks += 1
                entries.append(dict(kind=kind, coordinate=coordinate['coordinate'],
                                    common_denominator_polynomial_id=entry(common),
                                    final_reduced_fraction_id=target_id,
                                    common_over_final_denominator_polynomial_id=entry(tq),
                                    exact_final_denominator_times_quotient_equals_common=True,
                                    cleared_final_numerator_polynomial_id=entry(target_cleared),
                                    summands=summands, exact_cleared_sum_equals_final_numerator=True,
                                    final_polynomial_monomials=len(target_cleared.dict())))
        rows.append(dict(scalar_constraint_row=row['scalar_constraint_row'], entries=entries))
    report = dict(schema='actual.terminal.first.four-state.integer.common-denominator.v1',
                  variables=recipe['variables'],
                  sources=[dict(path=str(recipe_path), sha256=RECIPE_SHA),
                           dict(path=str(original_path), sha256=ORIGINAL_SHA)],
                  immutable_reduced_fraction_catalog_size=len(fractions),
                  sign_convention='The retained reduced product numerator already includes the original summand sign; assemble these products with plus.',
                  rows=rows, literal_integer_polynomial_catalog=catalog,
                  exact_reduced_denominator_quotient_products=quotient_checks,
                  exact_cleared_product_multiplications=product_checks,
                  exact_cleared_sum_identities=12, all_sparse_quotients_integral=True,
                  exact_signed_factor_units_and_multiplicities_retained=True,
                  original71_and31_fraction_catalog_unchanged=True,
                  kernel_coefficient_binding_proved=False, operator_or_source_changed=False,
                  ann_all_proved=False, seconds=time.perf_counter()-started)
    destination = OUT / OUTPUT_NAME
    if destination.exists():
        raise ValueError('preserve completed common-denominator sidecar')
    destination.write_text(json.dumps(report, separators=(',', ':')) + '\n')
    print(json.dumps(dict(path=str(destination), sha256=hashlib.sha256(destination.read_bytes()).hexdigest(),
                         bytes=destination.stat().st_size, integer_polynomials=len(catalog),
                         quotient_product_checks=quotient_checks, cleared_sum_checks=12,
                         seconds=report['seconds'])), flush=True)


if __name__ == '__main__':
    main()
