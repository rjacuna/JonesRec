"""Exact zero-obstruction certificate over R=Q(M)[t]_(t+1).

sage -python twobridge/trefoil_obstruction.py

This is a localized boundary-module result, not an assertion about the
unlocalized integral skein cokernel or minimal colored-Jones recurrences.
"""
import hashlib
import json
from pathlib import Path
from sage.all import matrix, vector, identity_matrix, PolynomialRing
from quantum_longitude import FM, M, tm, semilinear_apply
from skein_store import Store, digest
from trefoil_pipeline import DEFAULT_DB, encode_matrix

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT/'aj/data/trefoil_quantum_longitude_4d9d84c224bd3b6e.json'


def regular(c):
    """Membership in Q(M)[t]_(t+1), including Laurent powers of t."""
    return FM(c).denominator()(t=-1) != 0


def compute():
    data = json.loads(SOURCE.read_text())
    if not data['full_oriented_action_verified']:
        raise ValueError('input longitude action is not verified')
    D = matrix(FM, [[FM(c) for c in row] for row in data['skein_D']])
    E = matrix(FM, [[FM(c) for c in row] for row in data['reduced_E']])
    v = vector(FM, [1, 0])
    C = matrix(FM, [v, semilinear_apply(D, v, -1)]).transpose()
    determinant = C.det()
    expected = tm**4*(tm**4-M**4)/(M**4*(M**2-1))
    assert determinant == expected
    specialized_det = determinant(t=-1)
    assert specialized_det == -(M**2+1)/M**4 and specialized_det != 0
    inverse = C.inverse()
    assert C*inverse == identity_matrix(FM, 2)
    assert inverse*C == identity_matrix(FM, 2)
    assert all(regular(c) for A in (D, E, C, inverse) for c in A.list())
    assert regular(1/determinant)

    # A regular cyclic basis also gives the monic minimum-order peripheral
    # relation. Apply the coefficient twist when forming the second iterate.
    w = semilinear_apply(E, v, -1)
    CE = matrix(FM, [v, w]).transpose()
    w2 = semilinear_apply(E, w, -1)
    a, b = CE.solve_right(w2)
    assert w2-b*w-a*v == 0
    assert all(regular(c) for c in (a, b))
    P = PolynomialRing(FM, 'L'); L = P.gen()
    g = L**2-FM(b(t=-1))*L-FM(a(t=-1))
    A = (L-1)*(L+M**-6)
    assert g == A
    assert E.apply_map(lambda c: FM(c(t=-1))).charpoly('L') == A

    record = {
        'schema': 'trefoil-localized-specialization-obstruction-v1',
        'source_matrix_sha256': hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        'ring': 'R=Q(M)[t]_(t+1)', 'parameter': 'h=t+1',
        'ambient_module': 'S=R*1 + R*y',
        'boundary_image': 'N=R-span of longitude iterates of the empty link',
        'longitude': 'D*sigma, sigma(M)=t^-2*M',
        'cyclic_basis_columns': encode_matrix(C),
        'cyclic_basis_inverse': encode_matrix(inverse),
        'cyclic_determinant': str(determinant),
        'specialized_determinant': str(specialized_det),
        'basis_and_inverse_regular_at_t_minus_1': True,
        'N_equals_S': True,
        'cokernel_S_over_N': '0',
        'obstruction_cokernel_h_torsion': '0',
        'obstruction_Tor1_R_k_cokernel': '0',
        'specialization_kernel_quotient': 'ker(epsilon(theta))/image(epsilon(ker(theta))) = 0',
        'reduced_forward_generic_monic_relation': {'E_squared': '1', 'E': str(-b), 'constant': str(-a)},
        'specialized_relation_g': str(g), 'classical_reduced_A': str(A),
        'extra_factor_g_over_A': '1',
        'minimum_peripheral_order_over_fraction_field': 2,
        'minimum_colored_Jones_order_claimed': False,
        'unlocalized_obstruction_vanishing_claimed': False,
        'exceptional_meridian_warning': 'The determinant is not a unit before meridian localization; its residue vanishes when M^2=-1.'
    }
    store = Store(DEFAULT_DB)
    task = digest({'schema': record['schema'], 'matrix': record['source_matrix_sha256'], 'ring': record['ring']})
    store.put(task, 'obstruction-certificate', 0, record)
    target = ROOT/'aj/data'/('trefoil_obstruction_'+digest(record)[:16]+'.json')
    content = json.dumps(record, sort_keys=True, indent=2)+'\n'
    if target.exists():
        assert target.read_text() == content
    else:
        with target.open('x') as handle:
            handle.write(content)
    print('PASS regular cyclic basis and inverse: N=S; localized obstruction=0; g/A=1')
    print('Saved', target)
    return record


if __name__ == '__main__':
    compute()
