"""Exact Python original Et44x12 versus proved canonical recovery readback.

The immutable four-variable table retains the X2 slot.  Its coefficients
are independent of X2; X3 remains the actual third square.  No Sage is used.
"""
import copy
import hashlib
import json
from fractions import Fraction
from pathlib import Path

from certificate_811_terminal_first_difference4_readback import add, polynomial, factor_readback
from certificate_811_lower_qbinomial_color_readback import ONE, Z, equal, neg, radd, rmul

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT/'out/holonomic_source/parallel_811'
TABLE_PIN = 'a4f40d477c5be2f0784a8ed574e89a7f4e82ef6c2d9f89a19846357b78a13432'
FACE_PIN = '98d53c266e064b65d489c754e1d430cd38f7dab1e0b9271079a75eba2731bd93'
FIRST_PIN = '0f86b5d1ab0195b1c60bb20293b79edd119caf2c3a31ef5dc59a37c1634c93e4'
KEPT44 = [4,5,8,9,20,21,24,25,28,29,40,41]


def origin(path,pin=None):
    raw = path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    if pin is not None and sha != pin:
        raise ValueError('immutable original terminal recipe changed')
    return dict(path=str(path),sha256=sha,bytes=len(raw))


def convert_terms(terms,kind):
    result = {}
    for e,a,b in terms:
        if len(e) != kind or any(type(i) is not int or i < 0 for i in e):
            raise ValueError('terminal coefficient variable order differs')
        if kind == 5:
            if e[2] or e[3]:
                raise ValueError('canonical point matrix unexpectedly depends on X1 or X2')
            power = e[0],e[1],e[4]
        elif kind == 4:
            if e[2]:
                raise ValueError('stored terminal embedding unexpectedly depends on X2')
            power = e[0],e[1],e[3]
        else:
            # The five original scalar constraint coefficients are evaluated
            # at literal X1=1, exactly as in the kernel recovery definition.
            power = e[0],e[1],0
        result = add(result,{power:Fraction(int(a),int(b))})
    return result


def pair(record,kind):
    return convert_terms(record['numerator'],kind),convert_terms(record['denominator'],kind)


def record(p):
    return [[list(e),str(c.numerator),str(c.denominator)] for e,c in sorted(p.items())]


def factor3(recipe5):
    return dict(unit_numerator=recipe5['unit_numerator'],unit_denominator=recipe5['unit_denominator'],
                factors=[dict(polynomial=record(convert_terms(f['polynomial'],5)),multiplicity=f['multiplicity'])
                         for f in recipe5['factors']])


def matrices(face,first):
    terminal = face['terminal']
    E = {(e['row'],e['column']):pair(e,5) for e in terminal['original_pointwise_embedding44x16']['entries']}
    g = {i:pair(first['literal_fraction_catalog'][i],3) for i in range(66,71)}
    R8 = {(0,0):neg(g[66]),(0,2):neg(g[66]),(0,3):neg(g[67]),(0,5):neg(g[68]),
          (3,3):neg(g[69]),(3,5):neg(g[70])}
    R8.update({(a,j):ONE for j,a in enumerate([1,2,4,5,6,7])})
    R = {(2*a+d,2*j+d):f for (a,j),f in R8.items() for d in range(2)}
    Q = {(e['row'],e['column']):pair(e,5) for e in terminal['finite_constraint_elimination16x12']['entries']}
    if any(not equal(R.get((i,j),Z),Q.get((i,j),Z)) for i in range(16) for j in range(12)):
        raise ValueError('canonical original71 recovery differs from stored16x12 elimination')
    return E,R


def compare(table,face,first):
    if table['variables'] != ['v','N','X2','X3'] or table['retained_indices'] != KEPT44:
        raise ValueError('original twelve terminal coordinate selectors differ')
    if face['variables'] != ['v','N','X1','X2','X3']:
        raise ValueError('original point-source variable ordering differs')
    if face['terminal']['stable_source44_selectors'] != KEPT44:
        raise ValueError('stable source pointers differ from original table')
    E,R = matrices(face,first)
    actual = table['physical44_embedding']
    if actual['rows'] != 44 or actual['columns'] != 12:
        raise ValueError('original terminal image shape differs')
    products = {}
    for i in range(44):
        for j in range(12):
            result = Z
            used = []
            for k in range(16):
                if (i,k) in E and (k,j) in R:
                    result = radd(result,rmul(E[i,k],R[k,j]))
                    used.append(k)
            target = pair(actual['entries'][i][j],4)
            if not target[1] or not equal(result,target):
                raise ValueError('original Et differs from literal point44x16 times canonical recovery')
            products[i,j] = used
    # Locate the positive top/closed factor by its literal source position.
    positive = next(pair(e,5) for e in face['terminal']['positive_middle_single_term_embedding4x2']['entries']
                    if e['row']==2 and e['column']==0)
    for i in range(11):
        for j in range(6):
            scalar = pair(actual['entries'][4*i][2*j],4)
            for t in range(4):
                for d in range(2):
                    expected = Z if t%2 != d else rmul(scalar,ONE if t<2 else positive)
                    if not equal(expected,pair(actual['entries'][4*i+t][2*j+d],4)):
                        raise ValueError('minimal11x6 coefficient table does not recover original tail entries')
    return E,R,products


def main():
    paths = [OUT/'actual_integrated_terminal_constraint.json',
             OUT/'actual_integrated_second_face_source_recipe_selected_row3.json',
             OUT/'actual_integrated_terminal_two_first_cleared_recipe_char0.json']
    sources = [origin(path,pin) for path,pin in zip(paths,[TABLE_PIN,FACE_PIN,FIRST_PIN])]
    table,face,first = [json.loads(path.read_text()) for path in paths]
    E,R,products = compare(table,face,first)
    entries = table['physical44_embedding']['entries']
    stable = {(e['row'],e['column']):e for e in face['terminal']['original_stable_embedding44x12']['entries']}
    catalog,ids = [],{}
    sparse = []
    for i in range(44):
        for j in range(12):
            original = entries[i][j]
            if not original['numerator']:
                continue
            normalized = pair(original,4)
            literal = stable[i,j]
            if normalized != pair(literal,5):
                raise ValueError('stored original Et pair differs from portable exact-factor source')
            factors = factor3(literal['exact_denominator_factor_recipe'])
            factor_readback(factors,normalized[1])
            key = json.dumps(original,sort_keys=True)
            if key not in ids:
                ids[key] = len(catalog)
                catalog.append(dict(original_fraction4=original,
                    exact_fraction3=dict(numerator=record(normalized[0]),denominator=record(normalized[1]),
                                         exact_denominator_factor_recipe=factors)))
            sparse.append(dict(row=i,column=j,original_fraction_id=ids[key],
                               canonical_point_columns=products[i,j]))
    scalar_entries = []
    for i in range(11):
        for j in range(6):
            if entries[4*i][2*j]['numerator']:
                scalar_entries.append(dict(row=i,column=j,original44_row=4*i,original12_column=2*j,
                    original_fraction_id=ids[json.dumps(entries[4*i][2*j],sort_keys=True)],
                    canonical_point_columns=products[4*i,2*j]))
    mutations = 0
    # Alter each distinct nonzero scalar coefficient, then replay the full
    # rational identity. This tests the algebra rather than merely a hash.
    representatives = {}
    for e in scalar_entries:
        representatives.setdefault(e['original_fraction_id'],(e['original44_row'],e['original12_column']))
    for i,j in representatives.values():
        changed = copy.deepcopy(table)
        term = changed['physical44_embedding']['entries'][i][j]['numerator'][0]
        term[1] = str(int(term[1])+int(term[2]))
        try:
            compare(changed,face,first)
        except ValueError:
            mutations += 1
        else:
            raise ValueError('changed original Et scalar coefficient accepted')
    changed = copy.deepcopy(table)
    changed['retained_indices'][0] = 0
    try:
        compare(changed,face,first)
    except ValueError:
        mutations += 1
    else:
        raise ValueError('changed original terminal source selector accepted')
    result = dict(schema='actual.terminal.original.recovery.independent.readback.v1',
        sources=sources,canonical_kernel_source=origin(ROOT/'lean/JonesRec/Holonomic/TerminalFirstRecovery811.lean'),
        stored_variables4=['v','N','X2','X3'],point_variables5=['v','N','X1','X2','X3'],
        normalized_variables3=['v','N','X3'],stored_X2_exponents_all_zero=True,
        scalar_constraint_specialization='original71 coefficients66..70 at literal X1=1; unit64=1',
        retained_source44_selectors=KEPT44,point_source44_selectors=face['terminal']['pointwise_source44_selectors'],
        recovery_kept_first8=[1,2,4,5,6,7],canonical_recovery16x12_nonzero_entries=len(R),
        original_point44x16_nonzero_entries=len(E),
        canonical_recovery_equals_stored_elimination_positions=192,
        original_Et_equals_canonical_point_times_recovery_positions=528,
        original_Et_nonzero_entries=len(sparse),original_Et_zero_entries=528-len(sparse),
        original_fraction_catalog4=catalog,original_Et44x12_sparse=sparse,
        minimal_scalar11x6_nonzero_entries=scalar_entries,
        minimal_scalar_table_positions=66,minimal_scalar_nonzero_count=24,
        minimal_scalar_distinct_nonzero_fractions=len(representatives),
        actual_positive_tail_recipe='[[1,0],[0,1],[positiveRatio,0],[0,positiveRatio]]',
        canonical_factorization='Et=(terminalIncidentMatrix11x8*recoveryMatrix8x6) tensor positiveTerminalTail4x2',
        original_Et_fraction_denominator_factor_multiplicities_and_units_retained=True,
        rejected_coefficient_or_selector_mutations=mutations,
        generic_QQ_rational_cross_multiplication_complete=True,
        kernel_actual_canonical_source_recovery_commit='cc3e85e',
        kernel_original_Et_coefficient_binding_complete=False,
        original_Et_guard_kernel_binding_separately_required=True,
        independent_source_zero_premise=False,raw_target_modified=False,ann_all_proved=False)
    destination = OUT/'actual_terminal_original_canonical_recovery_readback.json'
    if destination.exists():
        if json.loads(destination.read_text()) != result:
            raise ValueError('preserve completed original terminal recovery readback')
    else:
        destination.write_text(json.dumps(result,indent=2)+'\n')
    scalar_catalog,scalar_ids = [],{}
    for original_id in representatives:
        scalar_ids[original_id] = len(scalar_catalog)
        original_record = catalog[original_id]['exact_fraction3']
        def two(ts):
            if any(e[2] for e,a,b in ts):
                raise ValueError('minimal scalar coefficient unexpectedly depends on X3')
            return [[e[:2],a,b] for e,a,b in ts]
        den_recipe = original_record['exact_denominator_factor_recipe']
        scalar_catalog.append(dict(full_original_Et_fraction_id=original_id,
            numerator=two(original_record['numerator']),denominator=two(original_record['denominator']),
            exact_denominator_factor_recipe=dict(unit_numerator=den_recipe['unit_numerator'],
                unit_denominator=den_recipe['unit_denominator'],
                factors=[dict(polynomial=two(f['polynomial']),multiplicity=f['multiplicity']) for f in den_recipe['factors']])))
    scalar_recipe = dict(schema='actual.terminal.original.recovery.scalar.recipe.v1',variables=['v','N'],
        sources=sources,full_independent_readback=origin(destination),
        literal_fraction_catalog2=scalar_catalog,
        scalar11x6_entries=[dict(row=e['row'],column=e['column'],fraction_id=scalar_ids[e['original_fraction_id']],
            original44_row=e['original44_row'],original12_column=e['original12_column'],
            canonical_point_columns=e['canonical_point_columns']) for e in scalar_entries],
        rows=11,columns=6,nonzero_positions=24,distinct_nonzero_original_fractions=18,
        literal_original_Et_variable_order=['v','N','X2','X3'],all_scalar_X2_X3_exponents_zero=True,
        coefficient_identity='scalar11x6=terminalIncidentMatrix11x8*recoveryMatrix8x6',
        full_table_identity='Et44x12=scalar11x6 tensor positiveTerminalTail4x2',
        tensor_full_table_coordinate_checks=528,recovery_coordinate_checks=192,
        original_guard_multiplicities_and_rational_units_retained=True,
        pure_rational_comparison_complete=True,kernel_original_coefficient_binding_complete=False,
        actual_source_recovery_kernel_commit='cc3e85e',independent_source_zero_premise=False,ann_all_proved=False)
    scalar_destination = OUT/'actual_terminal_original_canonical_recovery_scalar_recipe.json'
    if scalar_destination.exists():
        if json.loads(scalar_destination.read_text()) != scalar_recipe:
            raise ValueError('preserve completed minimal terminal scalar recipe')
    else:
        scalar_destination.write_text(json.dumps(scalar_recipe,indent=2)+'\n')
    print(json.dumps(dict(path=str(destination),sha256=origin(destination)['sha256'],
        bytes=destination.stat().st_size,original_positions=528,original_nonzero=96,
        minimal_scalar_nonzero=24,minimal_scalar_distinct_nonzero=len(representatives),
        rejected_mutations=mutations,scalar_recipe=origin(scalar_destination))),flush=True)


if __name__=='__main__':
    main()
