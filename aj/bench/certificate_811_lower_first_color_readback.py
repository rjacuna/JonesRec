"""Independent lower-first color coefficient and actual finite-source replay.

No Sage and no producer import.  Generic fractions are checked against the
immutable original rows; actual finite sums are checked over QQ at v=2.
"""
import argparse
import copy
import hashlib
import json
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

from certificate_811_terminal_first_difference4_readback import add, mul, polynomial
from certificate_811_lower_qbinomial_color_readback import (
    ONE, Z, dot, equal, evaluate, fraction, neg, radd, rmul,
)

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'out/holonomic_source/parallel_811'
FACE_PIN = '0371d64066b8cc63faa4dec971e2e813b922b1a20788320ee664a17c11a31898'
EXACT_PIN = 'bb4fef8133689d87150f683ee7188c5d78a55700b9bddf0f4a755ddfc2c9856f'
RECIPE_PIN = '355be246d1f0c648da329ea06eaa4f0d5c8aa5c00f181a91f0d97ed921a6d0b9'
RECIPE = OUT / 'actual_lower_first_color_three_rows_recipe.json'


def read(path, pin):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != pin:
        raise ValueError('immutable lower-first source changed')
    return json.loads(raw)


def mono(a, b=0):
    return {(a, b, 0): Fraction(1)}


def specialize(rec):
    def p(ts):
        result = {}
        for e, a, b in ts:
            if len(e) != 4 or any(type(x) is not int or x < 0 for x in e):
                raise ValueError('original physical source variable order differs')
            result = add(result, {(e[0], e[1], 0): Fraction(int(a), int(b))})
        return result
    return p(rec['numerator']), p(rec['denominator'])


def audit(recipe, face, exact):
    if recipe['variables'] != ['v', 'N'] or recipe['first8_groups'] != [0,1,2,4,5,6,7,10]:
        raise ValueError('actual lower source coordinate map differs')
    if [s['sha256'] for s in recipe['sources'][:2]] != [FACE_PIN, EXACT_PIN]:
        raise ValueError('original source pin differs')
    if [r['normalized_row'] for r in recipe['color_rows']] != [0,3,7]:
        raise ValueError('required three actual source rows differ')
    cat = [fraction(f) for f in recipe['literal_fraction_catalog2']]
    raw = recipe['original_fraction_catalog4']
    old = face['lower_transports']['3']['entries']
    decoded_raw = []
    for r in raw:
        specialized = fraction(r['specialized_at_X2_X3_1_fraction2'])
        if specialized != specialize(r['original_fraction4']):
            raise ValueError('raw four-variable source specialization differs')
        decoded_raw.append(specialized)
    C = add(mono(6,4), ONE[0], -1)
    T = add(mono(4,2), ONE[0], -1)
    E = [[Z]*8 for _ in range(11)]
    for i, g in enumerate([0,1,2,4,5,6,7,10]):
        E[g][i] = ONE
    E[3][1] = E[8][4] = neg(ONE)
    E[3][2] = E[8][6] = (mono(4,2), C)
    E[9][5] = ({e:-c for e,c in C.items()}, mul(mono(2,2),T))
    E[9][6] = (mono(2),T)
    actual_E = [[Z]*8 for _ in range(11)]
    seen = set()
    for e in recipe['lower_embedding11x8']:
        key = e['row'],e['column']
        if key in seen:
            raise ValueError('duplicate original lower image entry')
        seen.add(key)
        actual_E[key[0]][key[1]] = cat[e['fraction_id']]
    if any(not equal(a,b) for ar,br in zip(E,actual_E) for a,b in zip(ar,br)):
        raise ValueError('literal lower11x8 image coefficients differ')
    outside = cat[recipe['outside_color_ratio_fraction_id']]
    if not equal(outside, fraction(exact['outside_color_ratio'])):
        raise ValueError('actual lower outside factor differs')
    A = {}
    positions = 0
    for row in recipe['color_rows']:
        i = row['normalized_row']
        expected_physical = {0:0,3:16,7:40}[i]
        if row['original_physical_row'] != expected_physical or row['retained_source_group'] != expected_physical//4:
            raise ValueError('original retained physical row differs')
        if len(row['original_entries']) != 44:
            raise ValueError('original first color row is incomplete')
        M = []
        for col, pointer in enumerate(row['original_entries']):
            if pointer['physical_column'] != col or pointer['incident_group'] != col//4 or pointer['tail_coordinate'] != col%4:
                raise ValueError('original tail/incident column map differs')
            literal = raw[pointer['original_fraction_id']]['original_fraction4']
            if literal != old[expected_physical][col]:
                raise ValueError('pinned original numerator/denominator pair differs')
            value = decoded_raw[pointer['original_fraction_id']]
            if col%4 == 0:
                M.append(value)
            elif not equal(value,M[-1]):
                raise ValueError('closed tail color row differs after specialization')
            positions += 1
        A[i] = [cat[k] for k in row['normalized_color_fraction_ids']]
        support = [j for j,f in enumerate(A[i]) if f[0]]
        if support != {0:[0,3,7],3:[3,5,7],7:[7]}[i] or row['normalized_support'] != support:
            raise ValueError('normalized color source support differs')
        for k,value in enumerate(A[i]):
            from_original = rmul(dot(M,[r[k] for r in E]),(outside[1],outside[0]))
            if not equal(value,from_original) or not equal(value,fraction(exact['original_lower8_color_needed_rows'][str(i)][k])):
                raise ValueError('original El/outside coefficient comparison fails')
    alpha = [[cat[i] for i in row] for row in recipe['alpha3_gauged_color2_fraction_ids']]
    if any(not equal(a,fraction(b)) for ar,br in zip(alpha,exact['alpha3_actual_color2']) for a,b in zip(ar,br)):
        raise ValueError('genuine alpha3 source gauge coefficient differs')
    named = {name:cat[i] for name,i in recipe['named_compact_formula_fraction_ids'].items()}
    for f,name in [(A[0][0],'A00_A03_and_gauge_ratio'),(A[0][3],'A00_A03_and_gauge_ratio'),
                   (A[0][7],'A07'),(A[3][3],'A33_and_alpha3_gauged_top_ratio'),
                   (A[3][5],'A35'),(A[3][7],'A37'),(A[7][7],'A77')]:
        if not equal(f,named[name]):
            raise ValueError('named compact coefficient differs')
    child = rmul(rmul(named['birth_weight_color_ratio'],named['positive_top_at_zero_color_ratio']),
                 named['negative_top_at_zero_color_ratio'])
    if not equal(child,A[7][7]):
        raise ValueError('true child factor/gauge normalization differs')
    if not equal(rmul(named['A00_A03_and_gauge_ratio'],named['alpha3_ungauged_top_ratio']),alpha[1][1]):
        raise ValueError('alpha3 true top/gauge product differs')
    guards = {}
    for record in recipe['natural_index_guards']:
        p = polynomial([[e+[0],a,b] for e,a,b in record['polynomial']])
        if record['name'] in guards:
            raise ValueError('duplicate natural guard atom')
        if p not in [mono(1),mono(0,1)]:
            if len(p) != 2 or p.get((0,0,0)) not in [-1,1]:
                raise ValueError('unproved natural guard form')
            e = max(p)
            if p[e] != 1 or e[2] != 0 or e[0] <= 0:
                raise ValueError('natural guard exponent is not always positive')
        guards[record['name']] = p
    all_fraction_records = recipe['literal_fraction_catalog2']+[r['specialized_at_X2_X3_1_fraction2'] for r in raw]
    for f in all_fraction_records:
        for factor in f['exact_signed_denominator_factor_recipe']['factors']:
            p = polynomial([[e+[0],a,b] for e,a,b in factor['polynomial']])
            if guards.get(factor['name']) != p:
                raise ValueError('an original denominator factor has no exact natural guard')
    outside_record = recipe['literal_fraction_catalog2'][recipe['outside_color_ratio_fraction_id']]
    for factor in outside_record['exact_signed_numerator_factor_recipe']['factors']:
        p = polynomial([[e+[0],a,b] for e,a,b in factor['polynomial']])
        if guards.get(factor['name']) != p:
            raise ValueError('outside normalization inverse guard was dropped')
    for sign in [-1,1]:
        name = 'v^1*N^0'+('-' if sign < 0 else '+')+'1'
        if guards.get(name) != add(mono(1),ONE[0],sign):
            raise ValueError('quantum integer unit guard was dropped')
    for record in recipe['literal_fraction_catalog2']:
        p = fraction(record)[1]
        at_initial = {}
        for (a,b,z),c in p.items():
            at_initial = add(at_initial,{(a,0,0):c})
        if not at_initial:
            raise ValueError('a normalized fraction is identically singular at n=0')
    return cat,A,alpha,named,positions


def actual_source_replay(A,alpha,named):
    v = Fraction(2)
    @lru_cache(None)
    def qi(m):
        return (v**m-v**(-m))/(v-1/v)
    @lru_cache(None)
    def fac(m):
        if m < 0:
            raise ValueError('negative actual factorial argument')
        return Fraction(1) if not m else fac(m-1)*qi(m)
    def channel(a,n,k=0):
        return sum(((-1)**(j if a%2 else 0)*v**(a*j*(j+1))*qi(2*j+1)*fac(j+k)/fac(j-k)
                    for j in range(k,n+1)),Fraction(0))
    def top(a,n,k=0):
        j = n+1
        return (-1)**(j if a%2 else 0)*v**(a*j*(j+1))*qi(2*j+1)*fac(j+k)/fac(j-k)
    def U(n):
        return (-1)**(n+1)*fac(2*n+2)/fac(n+1)**2
    @lru_cache(None)
    def first(n):
        N = v**n
        result = [Fraction(0)]*8
        descriptors = [(0,0,0),(0,0,1),(0,1,0),(1,0,0),(1,0,1),(1,0,2),(1,1,0)]
        for k in range(n+1):
            H = (-1)**k*fac(n-k)/(fac(k)**2*fac(n+k+1))
            pos = [channel(2,n,k),top(2,n,k)]
            negs = [channel(-1,n,k),top(-1,n,k)]
            shape = [1,v**4*N*N/(v**4*N*N*v**(2*k)-1),v**2/(v**(2*k+2)-1)]
            for i,(a,b,s) in enumerate(descriptors):
                result[i] += H*pos[a]*negs[b]*shape[s]
        result[7] = U(n)*top(2,n)*top(-1,n)
        return result
    def gauge(n):
        return (-1)**n*v**(-n*n-2*n)
    def cubic(n):
        return [gauge(n)*channel(3,n),gauge(n)*top(3,n)]
    checks = []
    for n in range(9):
        old,new = first(n),first(n+1)
        for i in [0,3,7]:
            if sum((evaluate(f,v,n)*x for f,x in zip(A[i],old)),Fraction(0)) != new[i]:
                raise ValueError('original color fraction fails actual finite lower-first source')
        old3,new3 = cubic(n),cubic(n+1)
        for i in range(2):
            if sum((evaluate(f,v,n)*x for f,x in zip(alpha[i],old3)),Fraction(0)) != new3[i]:
                raise ValueError('alpha3 original color fails actual finite source/top')
        if old[0] != old3[0] or channel(3,n+1) != channel(3,n)+top(3,n):
            raise ValueError('actual cubic seed/sum endpoint differs')
        for name,value in [('A00_A03_and_gauge_ratio',gauge(n+1)/gauge(n)),
                           ('birth_weight_color_ratio',U(n+1)/U(n)),
                           ('positive_top_at_zero_color_ratio',top(2,n+1)/top(2,n)),
                           ('negative_top_at_zero_color_ratio',top(-1,n+1)/top(-1,n)),
                           ('alpha3_ungauged_top_ratio',top(3,n+1)/top(3,n))]:
            if evaluate(named[name],v,n) != value:
                raise ValueError('a true source factor ratio has wrong gauge/label')
        missing = evaluate(named['truncated_positive_top_missing_child_ratio'],v,n)
        if old[3]+missing*old[7] != old3[1]:
            raise ValueError('truncated positive-top q-binomial endpoint differs')
        checks.append(dict(n=n,exact_QQ_color_rows=[0,3,7],exact_QQ_alpha3_source_top=True,
                           qbinomial_seed=True,true_child_factor_ratios=True,
                           truncated_positive_top_true_child_endpoint=True))
    return checks


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mutation-audit',action='store_true')
    args = parser.parse_args()
    face = read(OUT/'actual_integrated_second_face_sources.json',FACE_PIN)
    exact = read(OUT/'actual_lower_qbinomial_color_first8_char0.json',EXACT_PIN)
    recipe = read(RECIPE,RECIPE_PIN)
    cat,A,alpha,named,positions = audit(recipe,face,exact)
    checks = actual_source_replay(A,alpha,named)
    mutations = 0
    if args.mutation_audit:
        for row_index in range(3):
            for column in recipe['color_rows'][row_index]['normalized_support']:
                changed = copy.deepcopy(recipe)
                ids = changed['color_rows'][row_index]['normalized_color_fraction_ids']
                ids[column] = ids[(column+1)%8]
                try:
                    audit(changed,face,exact)
                except (ValueError,IndexError):
                    mutations += 1
                else:
                    raise ValueError('changed color coefficient was accepted')
        for row_index in range(3):
            changed = copy.deepcopy(recipe)
            changed['color_rows'][row_index]['original_physical_row'] += 4
            try:
                audit(changed,face,exact)
            except ValueError:
                mutations += 1
            else:
                raise ValueError('changed original source selector was accepted')
        for atom in range(len(recipe['natural_index_guards'])):
            changed = copy.deepcopy(recipe)
            del changed['natural_index_guards'][atom]
            try:
                audit(changed,face,exact)
            except ValueError:
                mutations += 1
            else:
                raise ValueError('missing original guard was accepted')
    result = dict(schema='actual.lower.first.color.independent.readback.v1',source_sha256=RECIPE_PIN,
                  original_physical_positions=positions,normalized_coefficient_comparisons=24,
                  original_unique_fraction_specializations=12,signed_fraction_pairs=len(cat)+12,
                  actual_QQ_source_checks=checks,rejected_mutations=mutations,
                  all_natural_guard_exponents_positive=True,initial_n0_source_replayed=True,
                  no_weighted_first_endpoint_transport_evaluated=True,
                  generic_coefficient_replay_complete=True,kernel_actual_source_binding_complete=False,
                  independent_source_zero_premise=False,ann_all_proved=False)
    destination = OUT/'actual_lower_first_color_three_rows_readback.json'
    if destination.exists():
        raise ValueError('preserve completed independent lower-first source readback')
    destination.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)


if __name__ == '__main__':
    main()
