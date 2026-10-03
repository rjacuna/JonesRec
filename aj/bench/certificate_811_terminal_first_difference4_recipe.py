"""Split the literal71 terminal first defect before the two-state embedding.

Each four-state coordinate is replayed from original numerator/denominator
pairs by polynomial cross multiplication, independently of the nested Sage
source calculation.  This only changes the certificate representation.
"""
import argparse
import hashlib
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / 'aj'), str(ROOT / 'aj/bench')]
from sage.all import QQ, PolynomialRing, load, matrix, vector
from certificate_811_local import OUT

ORIGINAL_NAME = 'actual_integrated_terminal_two_first_cleared_recipe_char0.json'
ORIGINAL_SHA = '0f86b5d1ab0195b1c60bb20293b79edd119caf2c3a31ef5dc59a37c1634c93e4'
PRIMITIVE_NAME = 'actual_integrated_terminal_two_first_primitive_char0.sobj'
PRIMITIVE_SHA = '8f035f0f4370e059e68047ef086a2b0b27ea4110026a7be80252a6840332b1a5'
TARGET_NAME = 'actual_integrated_terminal_first_difference4_recipe_char0.json'


def checked_bytes(path, expected):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != expected:
        raise ValueError('immutable source changed: ' + str(path))
    return raw


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', default=str(OUT / TARGET_NAME))
    args = parser.parse_args()
    started = time.perf_counter()
    original_path, primitive_path = OUT / ORIGINAL_NAME, OUT / PRIMITIVE_NAME
    original = json.loads(checked_bytes(original_path, ORIGINAL_SHA))
    checked_bytes(primitive_path, PRIMITIVE_SHA)
    p = load(str(primitive_path))
    P = PolynomialRing(QQ, original['variables'])
    F = P.fraction_field()
    v, N, X = P.gens()

    def poly(records):
        return P({tuple(map(int, e)): QQ(a) / QQ(b) for e, a, b in records})

    def terms(a):
        return [[list(map(int, e)), str(c.numerator()), str(c.denominator())]
                for e, c in sorted(a.dict().items())]

    old = original['literal_fraction_catalog']
    pairs = [(poly(rec['numerator']), poly(rec['denominator'])) for rec in old]
    values = [F(a) / b for a, b in pairs]
    factors = {}

    def factor(a):
        if a not in factors:
            if not a:
                factors[a] = dict(unit_numerator='0', unit_denominator='1', factors=[])
                return factors[a]
            f = a.factor()
            unit = QQ(f.unit())
            rebuilt = P(unit)
            records = []
            for b, m in f:
                rebuilt *= b ** m
                records.append(dict(polynomial=terms(b), multiplicity=int(m)))
            if rebuilt != a:
                raise ArithmeticError('signed factor recipe fails')
            factors[a] = dict(unit_numerator=str(unit.numerator()),
                              unit_denominator=str(unit.denominator()), factors=records)
        return factors[a]

    for rec, (a, b) in zip(old, pairs):
        for polynomial, key in [(a, 'exact_numerator_factor_recipe'),
                                (b, 'exact_denominator_factor_recipe')]:
            f = rec[key]
            rebuilt = P(QQ(f['unit_numerator']) / QQ(f['unit_denominator']))
            for term in f['factors']:
                rebuilt *= poly(term['polynomial']) ** int(term['multiplicity'])
            if rebuilt != polynomial:
                raise ArithmeticError('original71 factor readback fails')

    catalog = []
    fraction_ids = {}

    def entry(f):
        f = F(f)
        if f not in fraction_ids:
            i = len(catalog)
            fraction_ids[f] = i
            a, b = f.numerator(), f.denominator()
            catalog.append(dict(id=i, numerator=terms(a), denominator=terms(b),
                                exact_signed_numerator_factor_recipe=factor(a),
                                exact_signed_denominator_factor_recipe=factor(b)))
        return fraction_ids[f]

    def matrix_old(record):
        result = matrix(F, int(record['rows']), int(record['columns']))
        ids = {}
        for e in record['entries']:
            i, j, fid = int(e['row']), int(e['column']), int(e['fraction_id'])
            result[i, j] = values[fid]
            ids[i, j] = fid
        return result, ids

    def row_old(record):
        ids = {int(e['column']): int(e['fraction_id']) for e in record}
        return vector(F, [values[ids[i]] if i in ids else F(0) for i in range(4)]), ids

    # The independent source is in QQ(v,N)(X); flatten only for the comparison.
    L = p['original_first_connection4x4'].base_ring()
    K = L.ring().base_ring()

    def scalar(f):
        def a(poly):
            return sum((P(c) * v ** i * N ** j for (i, j), c in poly.dict().items()), P(0))
        return F(a(f.numerator())) / a(f.denominator())

    def flat(f):
        def a(poly):
            return sum((scalar(K(c)) * X ** i for i, c in enumerate(poly.list())), F(0))
        return a(f.numerator()) / a(f.denominator())

    U, Uids = matrix_old(original['canceled_unweighted_pair4x4'])
    E, Eids = matrix_old(original['actual_negative_terminal_embedding4x2'])
    nestedU = -p['original_shifted_preproduct_D'] * p['original_first_connection4x4']
    nestedE = p['actual_negative_terminal_embedding4x2']
    if U != nestedU.apply_map(flat).change_ring(F) or E != nestedE.apply_map(flat).change_ring(F):
        raise ArithmeticError('original71 U/E differs from independent nested source')

    def exact_quotient(a, b):
        q, r = a.quo_rem(b)
        if r:
            raise ArithmeticError('cross multiplication common denominator is not divisible')
        return q

    def cross_check(raw_pairs, expected):
        # No fraction-field summation in this check: use the retained raw pairs.
        common = P(1)
        for sign, a, b in raw_pairs:
            common = common.lcm(b)
        ea, eb = expected.numerator(), expected.denominator()
        common = common.lcm(eb)
        cleared = sum((sign * a * exact_quotient(common, b) for sign, a, b in raw_pairs), P(0))
        wanted = ea * exact_quotient(common, eb)
        if cleared != wanted:
            raise ArithmeticError('independent original-pair polynomial multiplication fails')
        return dict(common_denominator=terms(common),
                    exact_signed_common_denominator_factor_recipe=factor(common),
                    common_denominator_monomials=len(common.dict()),
                    cleared_numerator_monomials=len(cleared.dict()),
                    exact_original_pair_cross_multiplication=True)

    rows = []
    for r, (oldrow, nested) in enumerate(zip(original['scalar_first_primitive_rows'], p['records'])):
        b, bids = row_old(oldrow['physical_flux4'])
        c, cids = row_old(oldrow['canceled_divided_shifted_flux4'])
        d = -c * U - b
        targetids = {int(e['column']): int(e['fraction_id'])
                     for e in oldrow['actual_effective_first_constraint_integrand2']}
        target = vector(F, [values[targetids[z]] if z in targetids else F(0) for z in range(2)])
        nested_d = -nested['divided_shifted_flux4'] * nestedU - nested['physical_flux4']
        if d != nested_d.apply_map(flat).change_ring(F):
            raise ArithmeticError('four-state defect differs from independent nested source')
        if d * E != target or target != nested['actual_terminal_constraint_first_row2'].apply_map(flat).change_ring(F):
            raise ArithmeticError('separate two-state embedding comparison fails')
        coordinates = []
        for z in range(4):
            raw = []
            summands = []
            for i, cfid in cids.items():
                if (i, z) not in Uids:
                    continue
                ufid = Uids[i, z]
                ca, cb = pairs[cfid]
                ua, ub = pairs[ufid]
                raw.append((-1, ca * ua, cb * ub))
                summands.append(dict(sign=-1, divided_flux_original_fraction_id=cfid,
                                     unweighted_pair_original_fraction_id=ufid,
                                     source_coordinate=i, reduced_product_fraction_id=entry(-values[cfid] * values[ufid])))
            if z in bids:
                ba, bb = pairs[bids[z]]
                raw.append((-1, ba, bb))
                summands.append(dict(sign=-1, physical_flux_original_fraction_id=bids[z],
                                     reduced_product_fraction_id=entry(-values[bids[z]])))
            check = cross_check(raw, d[z])
            if not d[z].denominator().subs({X: N ** 2}):
                raise ArithmeticError('reduced four-state difference has an endpoint pole')
            coordinates.append(dict(coordinate=z, difference_fraction_id=entry(d[z]),
                                    original_summands=summands, **check))
        embeddings = []
        for z in range(2):
            raw = []
            summands = []
            for i in range(4):
                if (i, z) not in Eids:
                    continue
                efid = Eids[i, z]
                ea, eb = pairs[efid]
                raw.append((1, d[i].numerator() * ea, d[i].denominator() * eb))
                summands.append(dict(difference_coordinate=i, difference_fraction_id=entry(d[i]),
                                     embedding_original_fraction_id=efid,
                                     reduced_product_fraction_id=entry(d[i] * values[efid])))
            check = cross_check(raw, target[z])
            embeddings.append(dict(coordinate=z, original_target_fraction_id=targetids.get(z),
                                   target_fraction_id=entry(target[z]), summands=summands, **check))
        rows.append(dict(scalar_constraint_row=r, differences4=coordinates, effective_embedding2=embeddings,
                         independent_nested_source_replay=True,
                         endpoint_regular_without_raw_weighted_pair_evaluation=True))
        print(json.dumps(dict(completed_scalar_row=r, coordinates4=4, embedding_coordinates2=2)), flush=True)

    report = dict(schema='actual.terminal.first.four-state.difference.recipe.v1', variables=list(P.variable_names()),
                  sources=[dict(path=str(original_path), sha256=ORIGINAL_SHA),
                           dict(path=str(primitive_path), sha256=PRIMITIVE_SHA)],
                  original71_fraction_count=len(old), original71_preserved=True,
                  four_state_identity='d4=(-dividedFlux4)*canceledUnweightedPair4-physicalFlux4',
                  effective_embedding_identity='d4*actualNegativeTerminalEmbedding4x2=actualEffectiveFirstConstraintIntegrand2',
                  rows=rows, literal_reduced_fraction_catalog=catalog,
                  exact_signed_factor_units_and_multiplicities_retained=True,
                  original_polynomial_pairs_checked_independently_of_nested_source=True,
                  raw_weighted_pair_first_endpoint_never_evaluated=True,
                  characteristic_zero_coefficient_replays=True,
                  kernel_coefficient_binding_proved=False, kernel_actual_finite_source_constraints_complete=False,
                  independent_Hgen_zero_premise=False, operator_or_source_changed=False, ann_all_proved=False,
                  seconds=time.perf_counter()-started)
    destination = Path(args.output)
    if destination.exists():
        raise ValueError('preserve completed four-state defect recipe')
    destination.write_text(json.dumps(report, separators=(',', ':')) + '\n')
    print(json.dumps(dict(path=str(destination), sha256=hashlib.sha256(destination.read_bytes()).hexdigest(),
                          bytes=destination.stat().st_size, reduced_fraction_count=len(catalog),
                          exact_four_state_coordinates=8, exact_embedding_coordinates=4,
                          seconds=report['seconds'])), flush=True)


if __name__ == '__main__':
    main()
