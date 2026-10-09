"""Export the actual classical 8_11 longitude matrix in both orientations.

Run with Sage. This is a character-algebra matrix, not a quantum skein
matrix or the companion matrix of the stored order-13 recurrence.
The basis is the CRT basis (1; 1,z,z^2; 1,z,...,z^9).
"""
import argparse
import hashlib
import json
import sqlite3
from pathlib import Path

from sage.all import QQ, PolynomialRing, block_diagonal_matrix, matrix, prod

ROOT = Path(__file__).resolve().parents[1]


def compute(snappy_check=False):
    source = ROOT / 'aj/data/k811_skein_specialization.json'
    data = json.loads(source.read_text())
    P = PolynomialRing(QQ, 'M')
    F = P.fraction_field()
    M = F.gen()
    Z = PolynomialRing(F, 'z')
    z = Z.gen()
    PL = PolynomialRing(F, 'L')
    L = PL.gen()

    def decode(record, argument):
        return sum(QQ(c)*argument**i for i, c in enumerate(record))

    def coefficient(record, argument):
        return decode(record['numerator'], argument)/decode(record['denominator'], argument)

    def encode(value):
        value = F(value)
        return {'numerator': [str(c) for c in value.numerator().list()],
                'denominator': [str(c) for c in value.denominator().list()]}

    def encode_matrix(value):
        return [[encode(c) for c in row] for row in value.rows()]

    def encode_poly(value):
        return [encode(c) for c in value.list()]

    factors = [Z([coefficient(c, M+1/M) for c in f]) for f in data['factors']]
    forward_blocks, reciprocal_blocks, block_records = [], [], []
    for f, record in zip(factors, data['summands']):
        degree = int(f.degree())
        reciprocal = Z([coefficient(c, M) for c in record['longitude']])
        forward = reciprocal.inverse_mod(f)
        assert (forward*reciprocal) % f == 1

        def multiplication(value):
            columns = [(value*z**j) % f for j in range(degree)]
            return matrix(F, [[column[i] for column in columns] for i in range(degree)])

        forward_block, reciprocal_block = multiplication(forward), multiplication(reciprocal)
        assert forward_block*reciprocal_block == 1
        forward_blocks.append(forward_block)
        reciprocal_blocks.append(reciprocal_block)
        block_records.append({'rank': degree, 'relation': encode_poly(f),
                              'forward_longitude': encode_poly(forward),
                              'reciprocal_longitude': encode_poly(reciprocal)})

    forward = block_diagonal_matrix(forward_blocks)
    reciprocal = block_diagonal_matrix(reciprocal_blocks)
    assert forward.nrows() == reciprocal.nrows() == 14
    assert forward*reciprocal == 1
    assert forward_blocks[0][0, 0] == 1
    assert forward_blocks[1] == -M**6*matrix.identity(F, 3)
    assert reciprocal_blocks[1] == -M**(-6)*matrix.identity(F, 3)
    norm = prod(PL(b.charpoly('L')) for b in forward_blocks)
    tenth = PL(forward_blocks[2].charpoly('L'))
    assert tenth(1) != 0 and tenth(-M**6) != 0
    assert tenth.gcd(tenth.derivative()) == 1
    fiber = forward_blocks[2].apply_map(lambda c: QQ(c(2)))
    from sage.all import vector
    basis_vector = vector(QQ, [1]+[0]*9)
    cyclic_columns = []
    for _ in range(10):
        cyclic_columns.append(basis_vector)
        basis_vector = fiber*basis_vector
    assert matrix(QQ, cyclic_columns).det() != 0
    reduced = norm // norm.gcd(norm.derivative())
    assert norm.degree() == 14 and reduced.degree() == 12

    with sqlite3.connect((ROOT/'out/jonesrec_ops.sqlite').as_uri()+'?mode=ro', uri=True) as con:
        row = con.execute("SELECT id,coeffs FROM ops WHERE knot='8_11' AND kind='A' "
                          "ORDER BY valid DESC,ord,terms,id DESC LIMIT 1").fetchone()
    terms = json.loads(row[1])
    sums = {}
    for b, j, e, c in terms:
        sums[b, j] = sums.get((b, j), 0)+c
    epsilon = PL(sum(c*M**(2*j)*L**b for (b, j), c in sums.items()))
    assert epsilon.degree() == 13
    assert norm == epsilon.monic()*(L+M**6)
    assert epsilon.monic().valuation(L+M**6) == 2

    result = {'schema': 'jonesrec.k811-classical-longitude-matrix.v1',
            'quantum_skein_matrix_computed': False,
            'coefficient_field': 'Q(M)',
            'basis': ['abelian: 1', 'cubic: 1,z,z^2', 'degree-10: 1,z,...,z^9'],
            'column_convention': 'column j contains coordinates of longitude times basis j',
            'trace_coordinates': 'x=tr(a)=M+M^-1, z=tr(ab)',
            'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
            'forward_orientation': 'Schubert peripheralWord(27,17); matches raw stored E powers',
            'reciprocal_orientation': 'inverse longitude; used by the previous CRT comparison',
            'forward_matrix': encode_matrix(forward),
            'reciprocal_matrix': encode_matrix(reciprocal),
            'blocks': block_records,
            'forward_characteristic_polynomial': encode_poly(norm),
            'forward_minimal_polynomial': encode_poly(reduced),
            'stored_comparison': {'operator_id': row[0], 'Q_substitution': 'Q=M^2',
                                  'L_exponent': 'b (not 13-b)',
                                  'identity': 'charpoly = monic(epsilon(Ahat))*(L+M^6)',
                                  'degree': 13, 'trefoil_multiplicity': 2},
            'checks': {'inverse_matrices': True, 'ranks': [1, 3, 10],
                       'characteristic_degree': 14, 'minimal_degree': 12,
                       'degree_10_block_cyclic_at_M2': True,
                       'stored_forward_specialization_identity': True}}
    if snappy_check:
        result['snappy_audit_at_M2'] = snappy_fiber_audit(forward, F)
    return result


def snappy_fiber_audit(forward, field):
    """Independent exact rational fiber calculation in SnapPy's generators.

    The chart b_12=1 misses the abelian representation; add its known
    longitude eigenvalue 1 only when comparing characteristic polynomials.
    This verifies the fiber and conventions, not a generic chart theorem.
    """
    import snappy
    from sage.all import diagonal_matrix, identity_matrix
    group = snappy.Manifold('8_11').fundamental_group()
    assert group.generators() == ['a', 'b'] and group.meridian() == 'Ba'
    ring = PolynomialRing(QQ, ('a', 'd'))
    a, d = ring.gens()
    mu = diagonal_matrix(ring, [2, QQ(1)/2])
    b = matrix(ring, [[a, 1], [a*d-1, d]])
    mats = {'a': b*mu, 'b': b}
    for name in ('a', 'b'):
        v = mats[name]
        mats[name.upper()] = matrix(ring, [[v[1, 1], -v[0, 1]], [-v[1, 0], v[0, 0]]])

    def rho(word):
        value = identity_matrix(ring, 2)
        for letter in word:
            value *= mats[letter]
        return value

    assert rho(group.meridian()) == mu
    ideal = ring.ideal([c for word in group.relators()
                        for c in (rho(word)-1).list() if c])
    gb = ideal.groebner_basis()
    assert ideal.dimension() == 0
    basis = ideal.normal_basis()
    assert len(basis) == 13
    nf = lambda p: p.reduce(gb)
    longitude = rho(group.longitude()).apply_map(nf)
    assert longitude[1, 0] == longitude[0, 1] == 0
    assert nf(longitude.det()) == 1
    positions = {monomial: i for i, monomial in enumerate(basis)}
    action = matrix(QQ, 13, 13)
    for j, monomial in enumerate(basis):
        value = nf(monomial*longitude[0, 0])
        for coeff, term in zip(value.coefficients(), value.monomials()):
            action[positions[term], j] = coeff
    at_two = forward.apply_map(lambda c: QQ(field(c)(2)))
    polynomials = PolynomialRing(QQ, 'L')
    L = polynomials.gen()
    assert polynomials(at_two.charpoly()) == (L-1)*polynomials(action.charpoly())
    assert polynomials(action.charpoly()).valuation(L+64) == 3
    return {'snappy_version': snappy.__version__,
            'M': 2, 'meridian': group.meridian(), 'longitude': group.longitude(),
            'relators': group.relators(), 'chart': 'mu=diag(2,1/2); b=[[a,1],[a*d-1,d]]',
            'basis': [str(m) for m in basis],
            'matrix': [[str(c) for c in row] for row in action.rows()],
            'longitude_holonomy': [[str(c) for c in row] for row in longitude.rows()],
            'checks': {'commutes_with_meridian': True, 'determinant_one': True,
                       'rank': 13, 'plus_abelian_matches_forward_matrix_charpoly': True,
                       'trefoil_factor': '(L+64)^3'},
            'scope': 'exact rational fiber M=2; no quantum skein inference'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path,
                        default=ROOT/'aj/data/k811_longitude_matrix.json')
    parser.add_argument('--snappy-check', action='store_true')
    args = parser.parse_args()
    result = compute(args.snappy_check)
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print('Saved exact classical 14x14 matrices in both orientations:', args.output)
    print('Verified: inverse matrices, CRT ranks 1+3+10, raw forward stored specialization.')
