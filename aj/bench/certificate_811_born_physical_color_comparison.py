"""Small exact integer factor binding for the original born C11 row zero.

This preserves the nine original signed pairs and the outside color gauge.
Only coefficient identities are exported; actual source transport is proved
independently in BornPhysicalColor811.
"""
import hashlib
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'out/holonomic_source/parallel_811'
PIN = '2a4a41326cd5c818d0a5349861be2ad3ca4d738de9db27e07d4fdca7de4dd6ff'
ONE = {(0, 0, 0): Fraction(1)}


def add(a, b):
    result = dict(a)
    for e, c in b.items():
        result[e] = result.get(e, Fraction(0)) + c
        if not result[e]:
            del result[e]
    return result


def mul(a, b):
    result = {}
    for e, c in a.items():
        for f, d in b.items():
            k = tuple(x + y for x, y in zip(e, f))
            result[k] = result.get(k, Fraction(0)) + c*d
            if not result[k]:
                del result[k]
    return result


def neg(a):
    return {e: -c for e, c in a.items()}


def mon(v=0, N=0, Y=0):
    return {(v, N, Y): Fraction(1)}


def parse(raw):
    result = {}
    for e, a, b in raw:
        if len(e) != 3 or any(type(i) is not int or i < 0 for i in e):
            raise ValueError('original born color variables differ')
        c = Fraction(int(a), int(b))
        if not c or tuple(e) in result:
            raise ValueError('zero/duplicate original born color polynomial term')
        result[tuple(e)] = c
    return result


def terms(a):
    return [[list(e), str(c.numerator), str(c.denominator)] for e, c in sorted(a.items())]


def pair(a):
    return dict(numerator=terms(a[0]), denominator=terms(a[1]))


def pairmul(a, b):
    return mul(a[0], b[0]), mul(a[1], b[1])


def same(a, b, why):
    if a != b:
        raise ValueError(why)


def main():
    source_path = OUT / 'actual_physical_e0_pullback_char0_recipe.json'
    raw = source_path.read_bytes()
    same(hashlib.sha256(raw).hexdigest(), PIN, 'immutable physical e0 pin differs')
    source = json.loads(raw)
    original = {r['column']: r for r in source['original_bare_born_C11_row0_pairs']}
    factors = dict(v=mon(v=1), N=mon(N=1), B=add(mon(v=2), neg(ONE)),
        A=add(mon(v=2, N=2), neg(ONE)), T=add(mon(v=4, N=2), neg(ONE)),
        C=add(mon(v=6, N=4), neg(ONE)), Tplus=add(mon(v=4, N=2), ONE),
        J=add(mon(v=10, N=4), neg(ONE)), L=add(mon(v=2, N=2), neg(mon(Y=1))),
        P=add(mon(v=4, N=2), neg(mon(Y=1))),
        E=add(mon(v=8, N=4), neg(ONE)), M=add(mon(v=4, N=2, Y=1), neg(ONE)))

    def product(unit, fs):
        out = {e: c*unit for e, c in ONE.items()}
        for name, power in fs:
            for _ in range(power):
                out = mul(out, factors[name])
        return out

    def recipe(unit, fs):
        return dict(unit_numerator=str(unit), unit_denominator='1',
                    factors=[[name, power] for name, power in fs], polynomial=terms(product(unit, fs)))

    F = [('A', 1), ('Tplus', 1), ('J', 2), ('L', 1)]
    original_recipes = [
        (1, F, -1, [('v', 18), ('N', 10), ('T', 2), ('C', 1), ('P', 1)]),
        (-1, F, -1, [('v', 22), ('N', 12), ('T', 2), ('P', 1)]),
        (-1, [('B', 1)] + F, -1, [('v', 13), ('N', 6), ('T', 2), ('C', 2), ('P', 1)])]
    outside = (product(1, F), product(1, [('v', 15), ('N', 8), ('T', 2), ('C', 1), ('P', 1)]))
    c0 = (neg(ONE), mon(v=4, N=2))
    c1 = (factors['C'], mon(v=8, N=4))
    inverse_qn_top = (mul(mon(v=2, N=2), factors['B']), factors['C'])
    compact = [pairmul(pairmul(outside, (mon(v=1), ONE)), c0),
               pairmul(pairmul(outside, (mon(v=1), ONE)), c1),
               pairmul(outside, inverse_qn_top)]
    # These are the rational images of all five factors in the actual
    # outsideColorRatio definition.  The edge factor includes its extra v.
    actual_factors = dict(
        scale_color=(factors['A'], product(1, [('v', 5), ('N', 4), ('T', 1)])),
        born_weight_color=(neg(mul(factors['C'], factors['E'])), product(1, [('v', 3), ('N', 2), ('T', 2)])),
        edge_color=(mul(mon(v=1), factors['L']), factors['M']),
        positive_upper=(product(1, [('v', 6), ('N', 4), ('J', 1), ('M', 1)]), mul(factors['C'], factors['P'])),
        negative_upper=(neg(factors['J']), product(1, [('v', 14), ('N', 6), ('C', 1)])))
    quantum_product = (ONE, ONE)
    for f in actual_factors.values():
        quantum_product = pairmul(quantum_product, f)
    same(mul(quantum_product[0], outside[1]), mul(outside[0], quantum_product[1]),
         'actual outside ratio factors differ from compact outside gauge')
    pattern = [0, 1, 0, 1, 0, 1, None, 0, 1, None, 2]
    mapping = []
    for col, kind in enumerate(pattern):
        if kind is None:
            if col in original:
                raise ValueError('original born color omitted-source coefficient is nonzero')
            continue
        o = original[col]
        same(mul(parse(o['numerator']), compact[kind][1]),
             mul(compact[kind][0], parse(o['denominator'])), 'original born coefficient differs')
        mapping.append([col, kind])
    same(len(mapping), 9, 'original born color support differs')
    comparisons = []
    for kind, col in enumerate([0, 1, 10]):
        o = original[col]
        nu, nf, du, df = original_recipes[kind]
        nr, dr = recipe(nu, nf), recipe(du, df)
        same(parse(o['numerator']), parse(nr['polynomial']), 'original numerator exact signed factors differ')
        same(parse(o['denominator']), parse(dr['polynomial']), 'original denominator exact signed factors differ')
        comparisons.append(dict(kind=kind, original_column=col, original_signed_pair=o,
            original_numerator_factor_recipe=nr, original_denominator_factor_recipe=dr,
            compact_fraction=pair(compact[kind]),
            original_numerator_times_compact_denominator=terms(mul(parse(o['numerator']), compact[kind][1])),
            compact_numerator_times_original_denominator=terms(mul(compact[kind][0], parse(o['denominator'])))))
    result = dict(schema='actual.born.physical.color.original11.compact.comparison.v1',
        variables=['v', 'N', 'Y'], source=dict(path=str(source_path), sha256=PIN, bytes=len(raw)),
        original_born_source_pins=source['sources'], original_signed_row0_pairs=source['original_bare_born_C11_row0_pairs'],
        original_selected_affine_indices=[0,1,2,4,5,6,7,8,10,11,15],
        actual_source_theorem='BornPhysicalColor811.actual_color_row',
        named_factors={name: terms(p) for name, p in factors.items()},
        compact_definitions=dict(outsideColorRatio=pair(outside), c0=pair(c0), c1=pair(c1),
            reciprocal_qn_2n3=pair(inverse_qn_top)),
        actual_quantum_outside_factor_images={name: pair(f) for name, f in actual_factors.items()},
        quantum_outside_product_comparison=dict(product=pair(quantum_product),
            left=terms(mul(quantum_product[0], outside[1])), right=terms(mul(outside[0], quantum_product[1]))),
        compact_formula='A*Tplus*J^2*L/(v^15*N^8*T^2*C*P)',
        compact_scalar_support_pattern=pattern, exact_original9_to_compact3_map=mapping,
        comparisons3=comparisons, original_zero_columns=[6,9],
        natural_scope='Field/QGeneric v; N=v^n,Y=(v^k2)^2,k2<=n; actual outside cancellation independently proved',
        compact_denominator_guard_atoms=['v','N','T','C','P'],
        original_quantum_guards=['qn(n+2)','qn(2n+3)','qn(n+2-k2)'],
        original_preproduct_guards_retained_by_pinned_sources=True,
        edge_color_extra_v_retained=True, genuine_first_child_retained=True,
        exact_characteristic_zero_coefficients=True, kernel_original_fraction_binding_complete=False,
        actual_born_moment_integration_kernel_complete=False, ann_all_proved=False)
    destination = OUT / 'actual_born_physical_C11_original_compact_comparison.json'
    if destination.exists():
        same(json.loads(destination.read_text()), result, 'preserve completed born color comparison')
    else:
        destination.write_text(json.dumps(result, separators=(',', ':'))+'\n')
    print(json.dumps(dict(artifact=dict(path=str(destination), sha256=hashlib.sha256(destination.read_bytes()).hexdigest(),
        bytes=destination.stat().st_size), original_coordinates=11, original_nonzero=9,
        unique_signed_fraction_comparisons=3, original_exact_signed_factor_products=6,
        actual_outside_factor_product_comparisons=1)), flush=True)


if __name__ == '__main__':
    main()
