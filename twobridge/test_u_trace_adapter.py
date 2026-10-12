"""Full optimized U/independent-slide reduction equals four existing traces."""
from sage.all import PolynomialRing, QQ
from le_geometry import as_curve
from skein_store import Store
from trefoil_pipeline import DEFAULT_DB
from annihilation_inputs import load, convert_trace, SMALL
from u_optimized_pipeline import fused_trace, curve_for
from u_dual_cuts import support_witness as dual
from u_support import support_witness, bounds

store = Store(DEFAULT_DB)
T = PolynomialRing(QQ, 't').fraction_field(); Z = PolynomialRing(T, 'z')
for knot, (presentation, braid) in SMALL.items():
    p, b = presentation
    for name in ('U', 'left', 'right'):
        curve = as_curve(curve_for(p, b, name))
        a = dual(curve); c = support_witness(curve, search=True)
        assert all(x <= y for x, y in zip(a['intersections'], c['intersections']))
        assert a['even_x'] == c['even_x']
    raw, dependencies = fused_trace(p, b, store, backend='laurent')
    reference = load(knot)
    candidate = convert_trace(raw, reference['mirror'])
    assert [[Z(c) for c in row] for row in candidate] == [
        [Z(c) for c in row] for row in reference['U_polynomial_in_z']], knot
    print('PASS full U + independently placed slide reduction and dual cut bounds', knot, flush=True)
