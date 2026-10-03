"""Small exact integer common-denominator leaves for all24 scalar Et entries."""
import hashlib
import json
from fractions import Fraction
from pathlib import Path

from certificate_811_terminal_first_difference4_readback import add, mul, quotient, factor_readback
from certificate_811_terminal_recovery_readback import convert_terms, pair

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT/'out/holonomic_source/parallel_811'
NAMES_PINS = [
    ('actual_terminal_original_canonical_recovery_scalar_recipe.json','8e1b4f72fcaa2701fc55af520bcdbac3368f24f7d970abb701354c799bcd5d0f'),
    ('actual_integrated_second_face_source_recipe_selected_row3.json','98d53c266e064b65d489c754e1d430cd38f7dab1e0b9271079a75eba2731bd93'),
    ('actual_integrated_terminal_two_first_cleared_recipe_char0.json','0f86b5d1ab0195b1c60bb20293b79edd119caf2c3a31ef5dc59a37c1634c93e4'),
]
ONE = {(0,0,0):Fraction(1)}


def terms(p):
    if any(c.denominator != 1 for c in p.values()):
        raise ValueError('noninteger terminal common coefficient')
    return [[list(e[:2]),str(c.numerator),'1'] for e,c in sorted(p.items())]


def main():
    sources,inputs = [],[]
    for name,pin in NAMES_PINS:
        path = OUT/name;raw = path.read_bytes();sha = hashlib.sha256(raw).hexdigest()
        if sha != pin:
            raise ValueError('immutable terminal comparison source changed')
        sources.append(dict(path=str(path),sha256=sha,bytes=len(raw)));inputs.append(json.loads(raw))
    scalar,face,original71 = inputs
    point = {(e['row'],e['column']):e for e in face['terminal']['original_pointwise_embedding44x16']['entries']}
    point_pairs = []
    for e in face['terminal']['original_pointwise_embedding44x16']['entries']:
        f = pair(e,5)
        if f not in point_pairs:
            point_pairs.append(f)
    if len(point_pairs)!=20:
        raise ValueError('literal original point fraction ID ordering changed')
    recovery_refs = {(0,0):(-1,66),(0,2):(-1,66),(0,3):(-1,67),(0,5):(-1,68),
                     (3,3):(-1,69),(3,5):(-1,70)}
    recovery_refs.update({(a,j):(1,64) for j,a in enumerate([1,2,4,5,6,7])})
    atoms,atom_ids = [],{}
    polynomials,poly_ids = [],{}

    def pid(p):
        value = terms(p);key = json.dumps(value)
        if key not in poly_ids:
            poly_ids[key] = len(polynomials);polynomials.append(value)
        return poly_ids[key]

    def factor_data(recipe,kind):
        unit = Fraction(int(recipe['unit_numerator']),int(recipe['unit_denominator']))
        powers = {}
        for f in recipe['factors']:
            p = convert_terms(f['polynomial'],kind) if kind != 2 else {
                tuple(e+[0]):Fraction(int(a),int(b)) for e,a,b in f['polynomial']}
            lead = p[max(p)]
            p = {e:c/lead for e,c in p.items()}
            unit *= lead**f['multiplicity']
            key = json.dumps(terms(p))
            if key not in atom_ids:
                atom_ids[key] = len(atoms);atoms.append(p)
            atom = atom_ids[key]
            powers[atom] = powers.get(atom,0)+f['multiplicity']
        if unit not in [-1,1]:
            raise ValueError('integer LCM requires an explicit nonunit numerical factor')
        return unit,powers

    def factor_recipe(unit,powers):
        return dict(unit_numerator=str(unit.numerator),unit_denominator=str(unit.denominator),
            factors=[dict(atom_id=i,polynomial=terms(atoms[i]),multiplicity=m) for i,m in sorted(powers.items()) if m])

    def factors_as_polynomial(unit,powers):
        p = {(0,0,0):unit}
        for i,m in powers.items():
            for _ in range(m):
                p = mul(p,atoms[i])
        return p

    rows = [];products = 0;quotients = 0
    for entry in scalar['scalar11x6_entries']:
        i,j = entry['row'],entry['column'];raw_terms = []
        for a in range(8):
            position = 4*i,2*a
            if position not in point or (a,j) not in recovery_refs:
                continue
            p = point[position];sign,gid = recovery_refs[a,j]
            g = original71['literal_fraction_catalog'][gid]
            pn,pd = pair(p,5);gn,gd = pair(g,3)
            pu,pp = factor_data(p['exact_denominator_factor_recipe'],5)
            gu,gp = factor_data(g['exact_denominator_factor_recipe'],3)
            powers = dict(pp)
            for atom,m in gp.items():powers[atom] = powers.get(atom,0)+m
            numerator = {e:sign*c for e,c in mul(pn,gn).items()};denominator = mul(pd,gd)
            if factors_as_polynomial(pu*gu,powers) != denominator:
                raise ValueError('original signed denominator product factor recipe differs')
            raw_terms.append(dict(sign=sign,original_point_fraction_id=point_pairs.index((pn,pd)),
                original_point_position=list(position),original71_fraction_id=gid,
                pn=pn,pd=pd,gn=gn,gd=gd,numerator=numerator,denominator=denominator,
                unit=pu*gu,powers=powers))
        target = scalar['literal_fraction_catalog2'][entry['fraction_id']]
        tn = {tuple(e+[0]):Fraction(int(a),int(b)) for e,a,b in target['numerator']}
        td = {tuple(e+[0]):Fraction(int(a),int(b)) for e,a,b in target['denominator']}
        tu,tp = factor_data(target['exact_denominator_factor_recipe'],2)
        common_powers = dict(tp)
        for term in raw_terms:
            for atom,m in term['powers'].items():common_powers[atom] = max(common_powers.get(atom,0),m)
        common = factors_as_polynomial(Fraction(1),common_powers)
        common_id = pid(common);cleared = {};summands = []
        for term in raw_terms:
            q = quotient(common,term['denominator'])
            if mul(q,term['denominator']) != common:
                raise ValueError('original signed denominator-times-quotient differs')
            powers = {a:m-term['powers'].get(a,0) for a,m in common_powers.items()}
            if factors_as_polynomial(1/term['unit'],powers) != q:
                raise ValueError('exact signed original quotient factorization differs')
            cleared_term = mul(term['numerator'],q);cleared = add(cleared,cleared_term)
            summands.append(dict(sign=term['sign'],original_point_fraction_id=term['original_point_fraction_id'],
                original_point_position=term['original_point_position'],original71_fraction_id=term['original71_fraction_id'],
                original_Pnumerator_id=pid(term['pn']),original_Pdenominator_id=pid(term['pd']),
                original_Gnumerator_id=pid(term['gn']),original_Gdenominator_id=pid(term['gd']),
                signed_original_product_numerator_id=pid(term['numerator']),
                original_product_denominator_id=pid(term['denominator']),
                exact_signed_original_product_denominator_factor_recipe=factor_recipe(term['unit'],term['powers']),
                common_over_original_product_denominator_id=pid(q),
                exact_signed_quotient_factor_recipe=factor_recipe(1/term['unit'],powers),
                cleared_signed_product_numerator_id=pid(cleared_term)))
            products += 1;quotients += 1
        tq = quotient(common,td)
        target_cleared = mul(tn,tq)
        if mul(tq,td) != common or target_cleared != cleared:
            raise ValueError('exact scalar Et common sum or target quotient differs')
        rows.append(dict(row=i,column=j,original_scalar_fraction_id=entry['fraction_id'],
            common_denominator_id=common_id,exact_signed_common_denominator_factor_recipe=factor_recipe(Fraction(1),common_powers),
            summands=summands,original_target_numerator_id=pid(tn),original_target_denominator_id=pid(td),
            common_over_original_target_denominator_id=pid(tq),
            exact_signed_target_quotient_factor_recipe=factor_recipe(1/tu,{a:m-tp.get(a,0) for a,m in common_powers.items()}),
            cleared_sum_numerator_id=pid(cleared),cleared_target_numerator_id=pid(target_cleared),
            exact_cleared_sum_equals_target=True))
        quotients += 1
    result = dict(schema='actual.terminal.recovery.scalar.integer.common.v1',variables=['v','N'],sources=sources,
        original_point_literal_fraction_ids='unique exact raw pairs in row-major original68 sparse entries; same20 IDs as SecondSourceTerminalBinding811',
        original_recovery_G_specialization='original71 X1=1, fractions66..70 with sign=-1; identity uses unit64 sign=+1',
        integer_polynomial_catalog=polynomials,denominator_atom_catalog=[terms(p) for p in atoms],
        scalar_identity_rows=rows,original_product_pairs=products,integer_denominator_quotients=quotients,
        scalar_common_sum_identities=len(rows),all42_zero_scalar_positions_have_empty_products=True,
        maximum_polynomial_monomials=max(len(p) for p in polynomials),
        original_preproduct_guards_retained=True,signed_units_and_factor_multiplicities_retained=True,
        generic_integer_coefficients=True,kernel_polynomial_comparisons_complete=False,
        independent_source_zero_premise=False,ann_all_proved=False)
    destination = OUT/'actual_terminal_recovery_scalar_common.json'
    if destination.exists():raise ValueError('preserve immutable scalar common recipe')
    destination.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(path=str(destination),sha256=hashlib.sha256(destination.read_bytes()).hexdigest(),
        bytes=destination.stat().st_size,products=products,quotients=quotients,rows=len(rows),
        integer_polynomials=len(polynomials),maximum_monomials=result['maximum_polynomial_monomials'])),flush=True)


if __name__=='__main__':main()
