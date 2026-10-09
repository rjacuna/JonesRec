"""Independent regression and interruption tests for the trefoil prototype."""
import tempfile
from pathlib import Path
from sage.all import GF, QQ, PolynomialRing, identity_matrix
from fusion_tangle import (annular_basis_matrix, chebyshev, compile_curves,
                           contract, fusion_rules)
from skein_store import Store
from le_geometry import peripheral, as_curve
from k811_longitude_first_jet import basis
from graph_bracket import bracket
import graph_bracket as G
from trefoil_pipeline import reconstruct, polynomial
from quantum_longitude import from_bracket


def run():
    fusion_rules()
    B = annular_basis_matrix(14)
    assert B.det() == 1 and B*B.inverse() == identity_matrix(QQ, 14)
    assert chebyshev(3) == [0, -2, 0, 1]
    for n in range(14):
        assert sum(c*(-2)**j for j, c in enumerate(chebyshev(n))) == (-1)**n*(n+1)
    curves = [as_curve(peripheral(3, 1, 0)[0])]+basis(1)
    spec = compile_curves(curves)
    exact = bracket(curves)
    F = GF(1000003)
    a = F(7)
    with tempfile.TemporaryDirectory() as tmp:
        db = Store(Path(tmp)/'resume.sqlite')
        try:
            contract(spec, F, a, db, stop_after=3)
            raise AssertionError('interruption was not injected')
        except InterruptedError:
            pass
        original = G.step_match
        calls = [0]
        def counted(*args, **kwargs):
            calls[0] += 1
            return original(*args, **kwargs)
        G.step_match = counted
        try:
            actual, task, reused = contract(spec, F, a, db)
            assert not reused and calls[0] > 0
            snapshot = db.get(task, 'frontier', 3)
            assert snapshot['layer'] == 3
            assert not db.get(task, 'frontier', 1)  # snapshots are self-contained, not contiguous ranges
            calls[0] = 0
            again, _, reused = contract(spec, F, a, db)
            assert again == actual and reused and calls[0] == 0
        finally:
            G.step_match = original
        ring = actual.parent()
        x, xp, y = ring.gens()
        expected = sum(F(c)*a**e*x**i*xp**j*y**k for (e, i, j, k), c in exact.d.items())
        assert actual == expected
        try:
            reconstruct(spec, db, stop_after_primes=1)
            raise AssertionError('CRT interruption was not injected')
        except InterruptedError:
            pass
        reconstructed, task, reused = reconstruct(spec, db)
        assert polynomial(reconstructed) == from_bracket(exact)
        again, _, reused = reconstruct(spec, db)
        assert reused and again == reconstructed
        verified = db.get(task, 'verification', 'crt')
        assert int(verified['modulus']) > 2*int(verified['coefficient_bound'])
        assert len(verified['sources']) >= 2  # the actual trefoil column needs multiple primes
        with db.connect() as connection:
            before = connection.execute('SELECT COUNT(*) FROM skein_bindings').fetchone()[0]
        reconstruct(spec, db)
        with db.connect() as connection:
            after = connection.execute('SELECT COUNT(*) FROM skein_bindings').fetchone()[0]
        assert before == after
    print('PASS annular colored-core change of basis; KL fusion rules; interrupted frontier restart; '
          'zero-work replay; multi-prime certified CRT; exact retained handlebody coordinates')


if __name__ == '__main__':
    run()
