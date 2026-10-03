"""Small original-to-normalized lower-first color recipe, without Sage.

The actual source is on k2=0.  Its negative node is closed, and its eighth
coordinate is the genuine first-created child.  Only three color rows are
exported.  This is coefficient/provenance data, not a kernel source proof.
"""
import hashlib
import json
from fractions import Fraction
from pathlib import Path

from certificate_811_terminal_first_difference4_readback import add, mul, quotient
from certificate_811_lower_qbinomial_color_readback import (
    ONE, Z, dot, equal, fraction, neg, radd, rmul,
)

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'out/holonomic_source/parallel_811'
FACE = OUT / 'actual_integrated_second_face_sources.json'
FACE_PIN = '0371d64066b8cc63faa4dec971e2e813b922b1a20788320ee664a17c11a31898'
EXACT = OUT / 'actual_lower_qbinomial_color_first8_char0.json'
EXACT_PIN = 'bb4fef8133689d87150f683ee7188c5d78a55700b9bddf0f4a755ddfc2c9856f'
RAW_PIN = '519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41'
DEST = OUT / 'actual_lower_first_color_three_rows_recipe.json'
GROUPS = [0, 1, 2, 4, 5, 6, 7, 10]


def origin(path, pin=None):
    raw = path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    if pin is not None and sha != pin:
        raise ValueError('immutable source changed: ' + str(path))
    return dict(path=str(path), sha256=sha, bytes=len(raw))


def terms(p):
    if any(c.denominator != 1 for c in p.values()):
        raise ValueError('nonintegral retained source polynomial')
    return [[list(e[:2]), str(c.numerator), '1'] for e, c in sorted(p.items())]


def mono(a, b=0):
    return {(a, b, 0): Fraction(1)}


ATOM_POLYS = [mono(1), mono(0, 1)]
ATOM_NAMES = ['v', 'N']
for a, b in [(1, 0), (1, 1), (2, 1), (3, 1), (3, 2), (4, 2), (5, 2)]:
    for sign in [-1, 1]:
        ATOM_POLYS.append(add(mono(a, b), ONE[0], sign))
        ATOM_NAMES.append(f'v^{a}*N^{b}{"-" if sign < 0 else "+"}1')


def factors(p, denominator=False):
    if not p:
        return dict(unit_numerator='0', unit_denominator='1', factors=[])
    remainder = dict(p)
    records = []
    for name, atom in zip(ATOM_NAMES, ATOM_POLYS):
        multiplicity = 0
        while remainder:
            try:
                reduced = quotient(remainder, atom)
            except ValueError:
                break
            remainder = reduced
            multiplicity += 1
        if multiplicity:
            records.append(dict(name=name, polynomial=terms(atom), multiplicity=multiplicity))
    if len(remainder) == 1 and (0, 0, 0) in remainder:
        unit = remainder[(0, 0, 0)]
    else:
        if denominator:
            raise ValueError('new original denominator atom needs an explicit natural guard')
        unit = Fraction(1)
        records.append(dict(name='retained_numerator_factor', polynomial=terms(remainder), multiplicity=1))
    return dict(unit_numerator=str(unit.numerator), unit_denominator=str(unit.denominator), factors=records)


def encode(f):
    return dict(numerator=terms(f[0]), denominator=terms(f[1]),
                exact_signed_numerator_factor_recipe=factors(f[0]),
                exact_signed_denominator_factor_recipe=factors(f[1], denominator=True))


def specialize(record):
    def p(ts):
        result = {}
        for (v, n, y, z), a, b in ts:
            result = add(result, {(v, n, 0): Fraction(int(a), int(b))})
        return result
    return p(record['numerator']), p(record['denominator'])


def main():
    sources = [origin(FACE, FACE_PIN), origin(EXACT, EXACT_PIN),
               origin(ROOT / 'out/qholo/8_11_ahat.json', RAW_PIN)]
    original = json.loads(FACE.read_text())['lower_transports']['3']['entries']
    exact = json.loads(EXACT.read_text())
    normalized = {int(i): [fraction(f) for f in exact['original_lower8_color_needed_rows'][i]]
                  for i in ['0', '3', '7']}
    outside = fraction(exact['outside_color_ratio'])
    C = add(mono(6, 4), ONE[0], -1)
    T = add(mono(4, 2), ONE[0], -1)
    E = [[Z] * 8 for _ in range(11)]
    for i, g in enumerate(GROUPS):
        E[g][i] = ONE
    E[3][1] = E[8][4] = neg(ONE)
    E[3][2] = E[8][6] = (mono(4, 2), C)
    E[9][5] = ({e: -c for e, c in C.items()}, mul(mono(2, 2), T))
    E[9][6] = (mono(2), T)
    raw_catalog, raw_ids = [], {}
    catalog, ids = [], {}

    def fid(f):
        record = encode(f)
        key = json.dumps(record, sort_keys=True)
        if key not in ids:
            ids[key] = len(catalog)
            catalog.append(record)
        return ids[key]

    def original_id(record):
        key = json.dumps(record, sort_keys=True)
        if key not in raw_ids:
            raw_ids[key] = len(raw_catalog)
            raw_catalog.append(dict(original_fraction4=record,
                                    specialized_at_X2_X3_1_fraction2=encode(specialize(record))))
        return raw_ids[key]

    color_rows = []
    for i in [0, 3, 7]:
        physical = 4 * GROUPS[i]
        M = [specialize(original[physical][4*k]) for k in range(11)]
        for j, expected in enumerate(normalized[i]):
            actual = rmul(dot(M, [row[j] for row in E]), (outside[1], outside[0]))
            if not equal(actual, expected):
                raise ValueError('original El/outside coefficient extraction fails')
        pointers = []
        for k in range(11):
            for tail in range(4):
                raw = original[physical][4*k+tail]
                if not equal(specialize(raw), M[k]):
                    raise ValueError('original closed-tail row differs after X3=1')
                pointers.append(dict(physical_column=4*k+tail, incident_group=k,
                                     tail_coordinate=tail, original_fraction_id=original_id(raw)))
        color_rows.append(dict(normalized_row=i, retained_source_group=GROUPS[i],
                               original_physical_row=physical, original_entries=pointers,
                               normalized_color_fraction_ids=[fid(f) for f in normalized[i]],
                               normalized_support=[j for j, f in enumerate(normalized[i]) if f[0]]))

    embedding = [dict(row=i, column=j, fraction_id=fid(f))
                 for i, row in enumerate(E) for j, f in enumerate(row) if f[0]]
    alpha = [[fraction(f) for f in row] for row in exact['alpha3_actual_color2']]
    # Named compact expressions retain signs and their original denominators.
    J = add(mono(10, 4), ONE[0], -1)
    v2minus = add(mono(2), ONE[0], -1)
    v2N2minus = add(mono(2, 2), ONE[0], -1)
    v4N2plus = add(mono(4, 2), ONE[0])
    formulas = {
        'A00_A03_and_gauge_ratio': neg((ONE[0], mono(3, 2))),
        'A07': (mul(mono(2, 2), v2minus), C),
        'A33_and_alpha3_gauged_top_ratio': (mul(mono(7, 4), J), C),
        'A35': (mul(mul(v2N2minus, v4N2plus), J), mul(mono(1), C)),
        'A37': (mul(mul(mono(8, 6), v2minus), J), mul(C, C)),
        'A77': (mul(v4N2plus, mul(J, J)), mul(mul(mono(3), T), C)),
        'alpha3_ungauged_top_ratio': ({e: -c for e, c in mul(mono(10, 6), J).items()}, C),
        'positive_top_at_zero_color_ratio': (mul(mono(6, 4), J), C),
        'negative_top_at_zero_color_ratio': ({e: -c for e, c in J.items()}, mul(mono(6, 2), C)),
        'birth_weight_color_ratio': neg((mul(C, add(mono(8, 4), ONE[0], -1)),
                                       mul(mono(3, 2), mul(T, T)))),
        'truncated_positive_top_missing_child_ratio': neg((mul(mono(5, 4), v2minus), C)),
    }
    comparisons = [(normalized[0][0], 'A00_A03_and_gauge_ratio'),
                   (normalized[0][3], 'A00_A03_and_gauge_ratio'),
                   (normalized[0][7], 'A07'), (normalized[3][3], 'A33_and_alpha3_gauged_top_ratio'),
                   (normalized[3][5], 'A35'), (normalized[3][7], 'A37'), (normalized[7][7], 'A77'),
                   (alpha[0][0], 'A00_A03_and_gauge_ratio'),
                   (alpha[0][1], 'A00_A03_and_gauge_ratio'),
                   (alpha[1][1], 'A33_and_alpha3_gauged_top_ratio')]
    if any(not equal(f, formulas[name]) for f, name in comparisons):
        raise ValueError('compact normalized source/color formula differs')
    if not equal(rmul(formulas['A00_A03_and_gauge_ratio'], formulas['alpha3_ungauged_top_ratio']), alpha[1][1]):
        raise ValueError('alpha3 top gauge convention differs')
    child_product = rmul(rmul(formulas['birth_weight_color_ratio'], formulas['positive_top_at_zero_color_ratio']),
                         formulas['negative_top_at_zero_color_ratio'])
    if not equal(child_product, normalized[7][7]):
        raise ValueError('genuine child color product differs')

    outside_id = fid(outside)
    alpha_ids = [[fid(f) for f in row] for row in alpha]
    formula_ids = {name: fid(f) for name, f in formulas.items()}
    atom_used = {'v^1*N^0-1', 'v^1*N^0+1'}
    for f in catalog + [r['specialized_at_X2_X3_1_fraction2'] for r in raw_catalog]:
        for item in f['exact_signed_denominator_factor_recipe']['factors']:
            atom_used.add(item['name'])
    # Extracting A8 divides by the outside ratio, so its numerator guards
    # remain even if the normalized color coefficients cancel them.
    for item in factors(outside[0], denominator=True)['factors']:
        atom_used.add(item['name'])
    guards = []
    for name, p in zip(ATOM_NAMES, ATOM_POLYS):
        if name not in atom_used:
            continue
        if name == 'v':
            proof = 'QGeneric.ne_zero'
        elif name == 'N':
            proof = 'N=v^n; pow_ne_zero n QGeneric.ne_zero, including n=0'
        else:
            lead = max(p)
            a, b = lead[:2]
            proof = f'N=v^n; exponent {a}+{b}*n is positive; QGeneric.pow_ne_one'
            if p.get((0, 0, 0)) == 1:
                proof += f' at twice that exponent rules out v^({a}+{b}*n)=-1'
        guards.append(dict(name=name, polynomial=terms(p), natural_index_proof_recipe=proof))
    report = dict(
        schema='actual.lower.first.color.three.rows.recipe.v1', variables=['v', 'N'], sources=sources,
        actual_face='k2=0, all natural n; original coefficient extraction at k3=0',
        first8_groups=GROUPS, color_rows=color_rows, original_fraction_catalog4=raw_catalog,
        literal_fraction_catalog2=catalog, lower_embedding11x8=embedding,
        outside_color_ratio_fraction_id=outside_id,
        alpha3_gauged_color2_fraction_ids=alpha_ids,
        named_compact_formula_fraction_ids=formula_ids,
        named_compact_formulas={
            'atoms': 'C=v^6*N^4-1, T=v^4*N^2-1, J=v^10*N^4-1; qi(x)=(x-x^-1)/(v-v^-1)',
            'A00_A03_and_gauge_ratio': '-1/(v^3*N^2)', 'A07': '1/qi(v^3*N^2)',
            'A33_and_alpha3_gauged_top_ratio': 'v^7*N^4*J/C',
            'A35': '(v^2*N^2-1)*(1+v^4*N^2)*J/(v*C)',
            'A37': 'v^8*N^6*(v^2-1)*J/C^2', 'A77': '(1+v^4*N^2)*J^2/(v^3*T*C)',
            'alpha3_ungauged_top_ratio': '-v^12*N^6*qi(v^5*N^2)/qi(v^3*N^2)',
            'positive_top_at_zero_color_ratio': 'v^8*N^4*qi(v^5*N^2)/qi(v^3*N^2)',
            'negative_top_at_zero_color_ratio': '-v^-4*N^-2*qi(v^5*N^2)/qi(v^3*N^2)',
            'birth_weight_color_ratio': '-qi(v^3*N^2)*qi(v^4*N^2)/qi(v^2*N)^2',
            'truncated_positive_top_missing_child_ratio': '-v^3*N^2/qi(v^3*N^2)',
            'genuine_child_color_quantum_product':
                'v^4*N^2*qi(v^4*N^2)*qi(v^5*N^2)^2/(qi(v^2*N)^2*qi(v^3*N^2))',
        },
        source_conventions=dict(
            N='v^n', X1='v^(2*k1)', quantum_integer='qi(v^m)=qn(v,m)',
            H='(-1)^k*qfac(n-k)/(qfac(k)^2*qfac(n+k+1)), 0<=k<=n',
            positive_state='[Z_2(n,[k]), top_2(n,[k])]',
            negative_state='[Z_-1(n,[k,0]), top_-1(n,[k,0])]; closed at k2=0',
            channel='Z_a(n,labels)=sum j=0..n (-1)^(a*j)*v^(a*j*(j+1))*qn(2*j+1)*product qfac(j+k)*rf(j-k)',
            top='same literal channel summand at j=n+1, with the actual remaining labels',
            volume_descriptors=[dict(coordinate=i, positive=p, negative=q, shape=s)
                for i, (p, q, s) in enumerate([(0,0,0),(0,0,1),(0,1,0),(1,0,0),(1,0,1),(1,0,2),(1,1,0)])],
            shapes=['1', 'v^4*N^2/(v^4*N^2*X1-1)', 'v^2/(v^2*X1-1)'],
            volumes='sum k1=0..n H(n,k1)*shape*positive_state[p]*negative_state[q]',
            child7='U(n)*top_2(n,[])*top_-1(n,[0])',
            U='(-1)^(n+1)*qfac(2*n+2)/qfac(n+1)^2',
            child_has_no_extra_quantum_factor=True,
            gauge='g(n)=(-1)^n*v^(-n^2-2*n)',
            alpha3_state='g(n)*[Z_3(n,[]),top_3(n,[])]',
            alpha3_true_top='top_3(n,[])=(-1)^(n+1)*v^(3*(n+1)*(n+2))*qn(2*n+3)',
            alpha3_sum_extension='Z_3(n+1,[])=Z_3(n,[])+top_3(n,[])',
            outside='scale(n)*H(n,0)*H(n,k3), scale(n)=v^(-2*n*(n+2))/qn(n+1)',
            outside_at_k3_0='v^(-2*n*(n+2))/qn(n+1)^3',
            outside_color_at_k3_0='v^-6*N^-4*(qi(v*N)/qi(v^2*N))^3',
            tail4='positive leaf2 state tensor negative leaf-3 state; retained in lower32',
            lower32='outside(n,k3)*first8(n) tensor tail4(n,k3)',
            scalar_extraction='A8=rows(0,16,40) of originalLower44Color(X3=1)*El44x32, tail column0, divided by outsideColorRatio',
            original_tail_closed_color_row_at_k3_0=[1,1,1,1]),
        natural_index_guards=guards,
        source_guard_recipes=[
            'v != 0 and v^2 != 1 from QGeneric',
            'every qfac used as a denominator has nonnegative natural argument; qfac(0)=1',
            'qi(v^m) with positive natural m is nonzero by QGeneric',
            'shape1 denominator exponent 4+2*n+2*k1 is positive',
            'shape2 denominator exponent 2+2*k1 is positive',
            'first finite box 0<=k1<=n; genuine child uses qfac(n+1), no weighted endpoint transport',
            'retain every original four-variable denominator in the raw catalog; specialize X2=X3=1 before checking the displayed exact factors',
        ],
        coefficient_replays=dict(original_positions=132, normalized_rows=3, normalized_positions=24,
                                 normalized_nonzero_occurrences=7, original_unique_fractions=len(raw_catalog),
                                 compact_formula_comparisons=10, child_factor_product=True),
        known_kernel_seed='LowerQBinomialSource811.actual_lower_transform',
        required_kernel_source_laws=[
            'actual lower-first8 color row0, retaining finite first upper creation against old child7',
            'actual lower-first8 color row3, retaining finite first lower/upper and genuine child7',
            'actual genuine child7 color product, with exact U/top2/top-1 normalization',
            'actual alpha3 finite sum extension and true top ratio, then multiply the explicit gauge',
            'literal original-to-normalized coefficient comparisons and all original/reduced guards',
            'lower32 equals outside*first8 tensor true tail4, for the actual remaining finite box',
        ],
        original_source_transports_kernel_proved=False, new_source_identity_kernel_proved=False,
        independent_source_zero_premise=False, raw_operator_sha256=RAW_PIN,
        raw_operator_literal_rows=457100, raw_target_divided=False, ann_all_proved=False,
    )
    all_atoms = {f['name'] for r in catalog for f in r['exact_signed_denominator_factor_recipe']['factors']}
    if not all_atoms.issubset({g['name'] for g in guards}):
        raise ValueError('a late named formula needs an unexported natural guard')
    if DEST.exists():
        raise ValueError('preserve immutable completed lower-first coefficient recipe')
    DEST.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(path=str(DEST), sha256=origin(DEST)['sha256'], bytes=DEST.stat().st_size,
                         original_unique_fractions=len(raw_catalog), fractions2=len(catalog),
                         normalized_supports=[r['normalized_support'] for r in color_rows])), flush=True)


if __name__ == '__main__':
    main()
