"""Independent integer replay of pinned original Et scalar common sums.

This reader has its own polynomial parser and arithmetic.  It does not import
the common recipe producer or normalize the original signed P/G pairs.
"""
import copy
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'out/holonomic_source/parallel_811'
COMMON_PIN = '5fc927170b7d67453062d6480478d77c67b69c1c0488557e2b9b660ce5045208'
INPUTS = [
    ('actual_terminal_original_canonical_recovery_scalar_recipe.json',
     '8e1b4f72fcaa2701fc55af520bcdbac3368f24f7d970abb701354c799bcd5d0f'),
    ('actual_integrated_second_face_source_recipe_selected_row3.json',
     '98d53c266e064b65d489c754e1d430cd38f7dab1e0b9271079a75eba2731bd93'),
    ('actual_integrated_terminal_two_first_cleared_recipe_char0.json',
     '0f86b5d1ab0195b1c60bb20293b79edd119caf2c3a31ef5dc59a37c1634c93e4'),
]
ONE = {(0, 0): 1}


def plus(a, b):
    out = dict(a)
    for e, c in b.items():
        out[e] = out.get(e, 0) + c
        if not out[e]:
            del out[e]
    return out


def times(a, b):
    out = {}
    for ea, ca in a.items():
        for eb, cb in b.items():
            e = tuple(x + y for x, y in zip(ea, eb))
            out[e] = out.get(e, 0) + ca * cb
            if not out[e]:
                del out[e]
    return out


def parse(records, dimension=2):
    out = {}
    for e, a, b in records:
        if len(e) != dimension or any(type(x) is not int or x < 0 for x in e):
            raise ValueError('invalid integer polynomial exponent')
        if str(int(a)) != a or b != '1' or not int(a) or tuple(e) in out:
            raise ValueError('noncanonical integer polynomial coefficient')
        out[tuple(e)] = int(a)
    return out


def original(records, kind, full_point=False):
    parsed = parse(records, kind)
    out = {}
    for e, c in parsed.items():
        if kind == 5:
            if e[2] or e[3] or (e[4] and not full_point):
                raise ValueError('original scalar P variable order/dependence differs')
            key = (e[0], e[1], e[4]) if full_point else e[:2]
        elif kind == 3:
            # The original recovery scalar is evaluated at literal X1=1.
            key = e[:2]
        else:
            key = e
        out = plus(out, {key: c})
    return out


def pair(record, kind, full_point=False):
    return tuple(original(record[k], kind, full_point) for k in ['numerator', 'denominator'])


def same(a, b, reason):
    if a != b:
        raise ValueError(reason)


def factor(record, atoms):
    if record['unit_denominator'] != '1' or record['unit_numerator'] not in ['1', '-1']:
        raise ValueError('common factor signed unit differs')
    result = {(0, 0): int(record['unit_numerator'])}
    seen = set()
    for item in record['factors']:
        atom = item['atom_id']
        multiplicity = item['multiplicity']
        if type(atom) is not int or not 0 <= atom < len(atoms) or atom in seen:
            raise ValueError('common factor atom ID differs')
        if type(multiplicity) is not int or multiplicity < 1:
            raise ValueError('common factor multiplicity differs')
        seen.add(atom)
        same(parse(item['polynomial']), atoms[atom], 'literal common factor atom differs')
        for _ in range(multiplicity):
            result = times(result, atoms[atom])
    return result


def compare(common, scalar, face, first):
    same(common['variables'], ['v', 'N'], 'common variable ordering differs')
    polynomials = [parse(p) for p in common['integer_polynomial_catalog']]
    atoms = [parse(p) for p in common['denominator_atom_catalog']]
    point_entries = face['terminal']['original_pointwise_embedding44x16']['entries']
    point = {(e['row'], e['column']): e for e in point_entries}
    full_pairs = []
    for e in point_entries:
        raw = pair(e, 5, True)
        if raw not in full_pairs:
            full_pairs.append(raw)
    same(len(full_pairs), 20, 'full original raw-pair enumeration differs')
    p_aliases = []
    for i in range(11):
        for a in range(8):
            if (4*i, 2*a) in point:
                raw = pair(point[4*i, 2*a], 5)
                if raw not in p_aliases:
                    p_aliases.append(raw)
    full_to_scalar = []
    for i, raw in enumerate(p_aliases):
        full = tuple({e+(0,): c for e, c in p.items()} for p in raw)
        full_to_scalar.append([full_pairs.index(full), i])
    same(full_to_scalar, [[i, j] for j, i in enumerate([0,2,3,4,8,9,10,14,15,16])],
         'full20 to scalar10 original P mapping differs')
    recovery = {(0,0):(-1,66), (0,2):(-1,66), (0,3):(-1,67), (0,5):(-1,68),
                (3,3):(-1,69), (3,5):(-1,70)}
    recovery.update({(a,j):(1,64) for j,a in enumerate([1,2,4,5,6,7])})
    targets = {(r['row'], r['column']): r for r in scalar['scalar11x6_entries']}
    rows = common['scalar_identity_rows']
    same({(r['row'], r['column']) for r in rows}, set(targets), '24 scalar target positions differ')
    same(len(rows), 24, 'scalar common sum count differs')
    products = quotients = cleared_products = 0
    for row in rows:
        i, j = row['row'], row['column']
        target = targets[i,j]
        same(row['original_scalar_fraction_id'], target['fraction_id'], 'target original fraction ID differs')
        tn, td = pair(scalar['literal_fraction_catalog2'][target['fraction_id']], 2)
        same(polynomials[row['original_target_numerator_id']], tn, 'target original numerator differs')
        same(polynomials[row['original_target_denominator_id']], td, 'target original denominator differs')
        d = polynomials[row['common_denominator_id']]
        same(factor(row['exact_signed_common_denominator_factor_recipe'], atoms), d, 'common factor product differs')
        used = [a for a in range(8) if (4*i,2*a) in point and (a,j) in recovery]
        same([s['original_point_position'] for s in row['summands']], [[4*i,2*a] for a in used],
             'original scalar multiplication support differs')
        total = {}
        for a, summand in zip(used, row['summands']):
            sign, gid = recovery[a,j]
            same(summand['sign'], sign, 'original recovery sign differs')
            same(summand['original71_fraction_id'], gid, 'original recovery G ID differs')
            p = point[4*i,2*a]
            same(summand['original_point_fraction_id'], full_pairs.index(pair(p,5,True)), 'original full point ID differs')
            pn, pd = pair(p,5)
            gn, gd = pair(first['literal_fraction_catalog'][gid],3)
            for key, expected in [('Pnumerator',pn), ('Pdenominator',pd), ('Gnumerator',gn), ('Gdenominator',gd)]:
                same(polynomials[summand['original_'+key+'_id']], expected, 'original signed P/G pair differs')
            num = {e: sign*c for e,c in times(pn,gn).items()}
            den = times(pd,gd)
            same(polynomials[summand['signed_original_product_numerator_id']], num, 'signed original numerator multiplication differs')
            same(polynomials[summand['original_product_denominator_id']], den, 'original denominator multiplication differs')
            same(factor(summand['exact_signed_original_product_denominator_factor_recipe'],atoms), den,
                 'original signed denominator factor multiplication differs')
            q = polynomials[summand['common_over_original_product_denominator_id']]
            same(times(den,q), d, 'integer product denominator quotient differs')
            same(factor(summand['exact_signed_quotient_factor_recipe'],atoms), q, 'integer quotient factors differ')
            cleared = times(num,q)
            same(polynomials[summand['cleared_signed_product_numerator_id']], cleared, 'cleared product numerator differs')
            total = plus(total,cleared)
            products += 1; quotients += 1; cleared_products += 1
        q = polynomials[row['common_over_original_target_denominator_id']]
        same(times(td,q), d, 'integer target denominator quotient differs')
        same(factor(row['exact_signed_target_quotient_factor_recipe'],atoms), q, 'target quotient factors differ')
        same(total, times(tn,q), 'cleared scalar sum differs from original target')
        same(polynomials[row['cleared_sum_numerator_id']],total,'literal cleared sum numerator differs')
        same(polynomials[row['cleared_target_numerator_id']],total,'literal cleared target numerator differs')
        quotients += 1
    # Prove the omitted42 positions have empty original product support.
    for i in range(11):
        for j in range(6):
            if (i,j) not in targets and any((4*i,2*a) in point and (a,j) in recovery for a in range(8)):
                raise ValueError('omitted zero scalar position has a nonempty original product')
    same((products,quotients,cleared_products),(26,50,26),'common denominator comparison counts differ')
    return dict(scalar_identities=24,signed_original_products=products,integer_denominator_quotients=quotients,
                cleared_product_numerators=cleared_products,original_zero_positions_with_empty_support=42,
                full20_to_scalar10_original_P_ID_map=full_to_scalar)


def pinned(path, pin):
    raw = path.read_bytes(); digest = hashlib.sha256(raw).hexdigest()
    same(digest,pin,'immutable common/source pin differs')
    return json.loads(raw),dict(path=str(path),sha256=digest,bytes=len(raw))


def main():
    common, common_origin = pinned(OUT/'actual_terminal_recovery_scalar_common.json', COMMON_PIN)
    inputs = [pinned(OUT/name,pin) for name,pin in INPUTS]
    source_data = [item[0] for item in inputs]
    counts = compare(common,*source_data)
    mutations = 0
    # Corrupt each of the50 quotient coefficients while retaining valid
    # integer syntax, and require exact multiplication replay to reject it.
    for row in common['scalar_identity_rows']:
        ids = [s['common_over_original_product_denominator_id'] for s in row['summands']]
        ids.append(row['common_over_original_target_denominator_id'])
        for index in ids:
            changed = copy.deepcopy(common)
            term = changed['integer_polynomial_catalog'][index][0]
            term[1] = str(int(term[1]) + (1 if int(term[1]) > 0 else -1))
            try:
                compare(changed,*source_data)
            except ValueError:
                mutations += 1
            else:
                raise ValueError('corrupted integer common quotient accepted')
    # Signed raw products must also retain the original recovery sign.
    for row_index,row in enumerate(common['scalar_identity_rows']):
        for term_index,_ in enumerate(row['summands']):
            changed = copy.deepcopy(common)
            changed['scalar_identity_rows'][row_index]['summands'][term_index]['sign'] *= -1
            try:
                compare(changed,*source_data)
            except ValueError:
                mutations += 1
            else:
                raise ValueError('corrupted original recovery sign accepted')
    result = dict(schema='actual.terminal.recovery.scalar.integer.common.independent.readback.v1',
                  common_recipe=common_origin,sources=[item[1] for item in inputs],**counts,
                  integer_polynomials=len(common['integer_polynomial_catalog']),
                  maximum_polynomial_monomials=max(map(len,common['integer_polynomial_catalog'])),
                  rejected_signed_product_or_quotient_mutations=mutations,
                  independent_integer_polynomial_arithmetic=True,
                  original_signed_raw_pairs_and_factor_multiplicities_retained=True,
                  kernel_polynomial_reflection_complete=False,ann_all_proved=False)
    destination=OUT/'actual_terminal_recovery_scalar_common_readback.json'
    if destination.exists():
        same(json.loads(destination.read_text()),result,'preserve completed independent common readback')
    else:
        destination.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(path=str(destination),sha256=hashlib.sha256(destination.read_bytes()).hexdigest(),
                          bytes=destination.stat().st_size,**counts,rejected_mutations=mutations)),flush=True)


if __name__ == '__main__':
    main()
