"""Exact figure-eight relation checks and convention rejection controls."""
import json
import sys
from sage.all import matrix, vector
from figure_eight_pipeline import (ROOT, DEFAULT_DB, RUN, compute,
                                  cyclic_relation, stored_comparison)
from quantum_longitude import FM, tm, M, semilinear_apply
from skein_store import Store


def run():
    # Replays all reconstruction and independent-bracket checks, not just
    # an exported boolean or the candidate operator's fitted sample window.
    record, comparison = compute(DEFAULT_DB)
    assert comparison['matches_peripheral_generator_up_to_coefficient_unit']
    assert record['minimum_peripheral_order'] == 3
    E = matrix(FM, [[FM(c) for c in row] for row in record['reduced_E']])
    coefficients, C = cyclic_relation(E)
    assert C.det() != 0
    assert C.det()(t=-1) != 0
    sys.path.insert(0, str(ROOT/'aj'))
    from opstore import OpStore
    u, meta = OpStore().best('4_1', 'A')
    # Check the unchanged stored polynomial on the actual orbit directly;
    # no division by its leading coefficient is needed for this identity.
    a = [sum((FM(c)*tm**(-4*(e-j))*M**(2*j)
              for (b, j, e), c in u.items() if b == i), FM(0))
         for i in range(4)]
    v = vector(FM, [1, 0, 0])
    orbit = [v]
    for i in range(3):
        orbit.append(semilinear_apply(E, orbit[-1], -1))
    zero = vector(FM, [0]*3)
    assert sum((a[j]*orbit[j] for j in range(4)), zero) == zero
    # Wrong index conversion, coefficient twist, and operator data must fail.
    wrong_index = [sum((FM(c)*tm**(-4*e)*M**(2*j)
                        for (b, j, e), c in u.items() if b == i), FM(0))
                   for i in range(4)]
    assert sum((wrong_index[j]*orbit[j] for j in range(4)), zero) != zero
    wrong_orbit = [v]
    for i in range(3):
        wrong_orbit.append(semilinear_apply(E, wrong_orbit[-1], 1))
    assert sum((a[j]*wrong_orbit[j] for j in range(4)), zero) != zero
    bad = list(a); bad[0] += 1
    assert sum((bad[j]*orbit[j] for j in range(4)), zero) != zero
    # A second identical run adds no bindings for this calculation. Other
    # knots may be computing concurrently in the shared append-only store.
    store = Store(DEFAULT_DB)
    with store.connect() as connection:
        before = connection.execute('SELECT COUNT(*) FROM skein_bindings WHERE task=?',
                                    (RUN,)).fetchone()[0]
    compute(DEFAULT_DB)
    with store.connect() as connection:
        after = connection.execute('SELECT COUNT(*) FROM skein_bindings WHERE task=?',
                                   (RUN,)).fetchone()[0]
    assert before == after
    print('PASS exact stored polynomial on quantum orbit; cyclic rank three; '
          'classical cyclic rank three; wrong index, twist and coefficient rejected; '
          'idempotent mathematical replay')


if __name__ == '__main__':
    run()
