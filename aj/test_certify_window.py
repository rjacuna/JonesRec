"""aj/certify_minimal.py's windows: "a factor P does not kill J_g" counts only a nonzero value of v = P J_g past the
last index k with tc(Q)(g^k) = 0, Q the left quotient (Ahat_g = Q P).  Regression: tc(Q) vanishing at x = 2^3 makes v
nonzero on indices 0..3 and zero from 4 on (its germ is 0), which the checker before 2026-09-30 counted as "does not
kill".  Also the exact power-root search that replaced a float logarithm.

    sage -python aj/test_certify_window.py
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.argv = sys.argv[:1]
import certify_minimal as cm
from sage.all import QQ, PolynomialRing
from ore_algebra import OreAlgebra
g = QQ(2); R = PolynomialRing(QQ, 'x'); x = R.gen(); A = OreAlgebra(R, ('Q', {x: g * x}, {})); E = A.gen()
P = E - 1
def seq(Q, v0, n=30):
    v = [QQ(v0)]
    for k in range(n): v.append(-Q[0](g ** k) * v[-1] / Q[1](g ** k))
    s = [QQ(0)]
    for k in range(n): s.append(s[-1] + v[k])
    return s
Q1 = E - (x - 8)                       # tc(Q1) = -(x - 8) vanishes at x = 2^3: v is zero from index 4 on
L1 = Q1 * P; s1 = seq(Q1, 1)
assert all(y == 0 for y in cm.apply_op(L1, s1, g))
w1 = cm.window_test(L1, P, s1, g); print('tc root at 2^3:', w1)
assert w1['kills_J'] is False and w1['window_start'] == 4 and w1['nonzero_past_window'] is False
Q2 = E - 2; L2 = Q2 * P; s2 = seq(Q2, 1)
w2 = cm.window_test(L2, P, s2, g); print('no root:      ', w2)
assert w2['window_start'] == 0 and w2['nonzero_past_window'] is True
assert cm.last_power_root((x - 8) * (x - 32) * (x - 3) * (x + 4), g) == 5 and cm.last_power_root(x - 3, g) is None
assert cm.last_power_root(R(0), g) == -1 and cm.last_power_root(x - 1, g) == 0
print('window tests pass')
