"""Exact equivalence, framed pairing, migration and CRT acceptance tests."""
from tempfile import TemporaryDirectory
from pathlib import Path
from sage.all import PolynomialRing
from le_geometry import peripheral, as_curve
from slide_geometry import slide
from basis_geometry import basis
from bracket_first_jet import product_jet
from skein_store import Store, digest
import relative_fusion as F
from mixed_fusion_tree import trees, KL
from u_laurent_engine import compile_diagram, evaluate, to_legacy, migrate, old_coefficient
from u_laurent_crt import reconstruct
from u_moment_engine import loop, compile_curve, evaluate as moment, colors
from u_support import support_witness, bounds, nodes, interpolate, eigenvalue, writhe


def check():
    P = PolynomialRing(KL.R, names=('X', 'y')); X, y = P.gens()
    bound = {'X': 2, 'y': 3, 'total': 3}
    expected = (KL.A**2+KL.A**-3)*X**2*y+X*y**2+3*y**3-X+1
    values = {(a, b): expected(X=eigenvalue(a)**2, y=eigenvalue(2*b)) for a, b in nodes(bound)}
    assert interpolate(values, bound) == expected
    try:
        old_coefficient([[0, 0, 0, '1/(A+1)']])
    except ValueError:
        pass
    else:
        raise AssertionError('non-Laurent checkpoint accepted')
    for colors0 in ((1, 1, 1), (2, 1, 2, 1), (2, 2, 1, 1)):
        for p in range(len(colors0)-1):
            for state in trees(colors0):
                vector = {state: KL.R(1)}
                assert loop(colors0, vector, p, 2, lambda d: KL.R(1)) == vector
    print('PASS triangular interpolation, rejected poles, two-object F inverses', flush=True)
    for knot, p, b in [('3_1', 3, 1), ('4_1', 5, 3), ('5_1', 5, 1), ('5_2', 7, 5)]:
        pts = peripheral(p, b, 0)[0]; curves = [as_curve(pts)]
        expected, oldstats = F.evaluate(curves, [1])
        spec, _ = compile_diagram(curves)
        actual, stats = evaluate(spec)
        assert to_legacy(actual) == expected, knot
        assert writhe(curves[0]) == product_jet(pts, 0)[1](x=-2, y=-2)/6
        witness = support_witness(curves[0], search=True); bo = bounds(witness, 0)
        for (_, a, bb, v), coefficient in actual.items():
            assert (a+bb) % 2 == 0 and (a+bb)//2 <= bo['X'] and v <= bo['y']
            assert (a+bb)//2+v <= bo['total']
        for points in [pts]+list(slide(p, b)):
            diagram, _ = compile_curve(points)
            reference, _ = F.evaluate([as_curve(points)], [1])
            for a, bb in ((0, 0), (1, 0), (1, 1)):
                answers = [moment(diagram, a, bb, method=method)[0]
                           for method in ('forward', 'bilinear', 'fraction-free')]
                assert answers[0] == answers[1] == answers[2], (knot, a, bb)
                scalar = reference(x=eigenvalue(a), xp=eigenvalue(a), y=eigenvalue(2*bb))
                assert colors(answers[0], 0)[0] == scalar, (knot, a, bb, 'framing')
        print('PASS', knot, 'Laurent U0, cut support, writhe, peripheral/slide moments (all three methods)', flush=True)
    curves = [as_curve(peripheral(3, 1, 0)[0])]
    expected, _ = F.evaluate(curves, [1]); spec, _ = compile_diagram(curves)
    with TemporaryDirectory() as directory:
        store = Store(Path(directory)/'test.sqlite')
        from figure_eight_fused_residual import diagram_record
        import hashlib
        sources = {name: hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
                   for name in ('relative_fusion.py', 'fusion_tangle.py', 'graph_bracket.py', 'skein2disk.py')}
        old = digest({'test': 'legacy-migration'})
        store.put(old, 'input', 0, {'geometry': diagram_record(curves), 'colors': [1], 'sources': sources})
        try:
            F.evaluate(curves, [1], store=store, task=old, max_states=0)
        except RuntimeError:
            pass
        target = digest({'test': 'Laurent-migration'})
        migrate(store, old, curves, spec, target)
        try:
            evaluate(spec, store, target, max_states=0)
        except RuntimeError:
            pass
        result, _ = evaluate(spec, store, target, max_states=100000)
        assert to_legacy(result) == expected
        assert evaluate(spec, store, target)[0] == result
        result, receipt = reconstruct(spec, store)
        assert to_legacy(result) == expected
        assert int(receipt['modulus']) > 2*int(receipt['bound'])
        assert reconstruct(spec, store)[1] == receipt
    print('PASS exact migration, guard/resumption, deterministic symbolic-A CRT and idempotence', flush=True)


if __name__ == '__main__':
    check()
