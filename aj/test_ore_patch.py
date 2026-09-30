"""Tests for aj/ore_patch.py, the runtime fix of ore_algebra 0.5's q-case right_factors(order=1).

  * the regressions: L = (Q - 3x).lclm(Q - 5x) at q = 2 has both right factors found (0.5 finds none); the review's
    q = 5 operator with a class of dimension 3 (h, p h, p' h) and a fourth factor, which the first version of the
    patch lost to its count-based pruning, is returned as two classes (3 + 1) with nothing lost and no overlap;
  * 0.5's own q-case doctests of right_factors give the same answers patched;
  * stress: random lclm's of 2-4 q-hypergeometric first-order operators b x^max(-gamma,0) Q - c a x^max(gamma,0)
    (x^gamma growth, gamma in -3..4, rational parts of degree <= 3, shared phi's), times random left multipliers of
    order 1 or 2, q in {2, 3, 5}, plus the review's adversarial families (classes of dimension 2 and 3 built as
    h, p(x) h; equal local data at 0 and oo with different finite singularities; several slopes with q-shifted phi's):
    every known right factor must be found (it lies in the span of one returned class: the lclm of that class with it
    has the class's order) and every returned factor must divide exactly; overlapping classes (the lclm of everything
    returned has order below the total dimension) are counted and reported;
  * the guard: only q in {2, 3, 5} is accepted (3/2, 7, 1/2, -2 are refused).

    sage -python aj/test_ore_patch.py            # unit layer: regression, doctests, a stress sample (well under 60 s)
    sage -python aj/test_ore_patch.py --full     # the whole stress run
"""
import sys, os, time, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sage.all import QQ, PolynomialRing
from ore_algebra import OreAlgebra
import ore_patch
from ore_algebra.q_operator_1_1 import UnivariateQRecurrenceOperatorOverUnivariateRing as QOp
STOCK = (QOp._local_data_at_special_points, QOp.right_factors)      # 0.5's own, kept to show the bug is real
ore_patch.install()
PATCHED = (QOp._local_data_at_special_points, QOp.right_factors)

Rx = PolynomialRing(QQ, 'x'); x = Rx.gen()
fails = []


def ok(cond, what):
    print("  %s  %s" % ('ok    ' if cond else 'FAILED', what), flush=True)
    if not cond: fails.append(what)


def found_all(L, ops, B, Fs=None):
    """(all known factors found, all returned factors exact)."""
    if Fs is None: Fs = L.right_factors(order=1)
    exact = all(L % f == 0 for grp in Fs for f in grp)
    lost = [o for o in ops if not any(B(o).lclm(*[B(h) for h in grp]).order() == len(grp) for grp in Fs)]
    return not lost, exact


def rpoly(rng, d, lo=-4, hi=4):
    while True:
        p = Rx([rng.randint(lo, hi) for _ in range(d + 1)])
        if p != 0 and p[0] != 0: return p


def family1(seed, trials=80):
    """lclm of 2-3 first-order operators with linear rational parts, half of them times x Q + c (stress.py)."""
    rng = random.Random(seed)
    for _ in range(trials):
        g = QQ(rng.choice([2, 3, 5])); B = OreAlgebra(Rx, ('Q', {x: g * x}, {})); Q = B.gen()
        ops = []
        for j in range(rng.choice([2, 3])):
            gam = rng.choice([0, 1, 2, 3, -1, -2])
            a = Rx([rng.randint(-3, 3) for _ in range(2)]); b = Rx([rng.randint(-3, 3) for _ in range(2)])
            if a == 0 or b == 0 or a[0] == 0 or b[0] == 0: continue
            c = QQ(rng.choice([1, -1, 2, 3]))
            ops.append(b * x ** max(-gam, 0) * Q - c * a * x ** max(gam, 0))
        if len(ops) < 2: continue
        L = ops[0].lclm(*ops[1:])
        if rng.random() < 0.5: L = (x * Q + rng.randint(1, 4)) * L
        yield g, B, L, ops


def family2(seed, trials=40):
    """lclm of 3-4 first-order operators, rational parts of degree <= 3, shared phi's up to powers of q, times a
    random order-2 left multiplier (stress2.py)."""
    rng = random.Random(seed)
    for _ in range(trials):
        g = QQ(rng.choice([2, 3, 5])); B = OreAlgebra(Rx, ('Q', {x: g * x}, {})); Q = B.gen()
        phis = [QQ(rng.choice([1, -1, 2, 3, -3])) for _ in range(2)]
        ops = []
        for j in range(rng.choice([3, 4])):
            gam = rng.choice([0, 1, 2, 3, 4, -1, -2, -3])
            a, b = rpoly(rng, rng.randint(0, 3)), rpoly(rng, rng.randint(0, 3))
            c = rng.choice(phis) * g ** rng.randint(-2, 2)
            ops.append(b * x ** max(-gam, 0) * Q - c * a * x ** max(gam, 0))
        try: L = ops[0].lclm(*ops[1:])
        except Exception: continue
        L = (rpoly(rng, 2) * Q ** 2 + rpoly(rng, 1) * Q + rpoly(rng, 2)) * L
        yield g, B, L, ops


def _adv(fam, seed, trials):
    """The review's adversarial families (review/adv_stress.py), q in {2, 3, 5}."""
    rng = random.Random(seed)

    def rp(d, lo=-4, hi=4):
        while True:
            p = Rx([rng.randint(lo, hi) for _ in range(d + 1)])
            if p != 0 and p[0] != 0 and p.degree() == d: return p

    def hyp(B, c, gam, a, b):   # y(qx)/y(x) = c x^gam a(x)/b(x)
        Q = B.gen(); return b * x ** max(-gam, 0) * Q - c * a * x ** max(gam, 0)
    for _ in range(trials):
        g = QQ(rng.choice([2, 3, 5])); B = OreAlgebra(Rx, ('Q', {x: g * x}, {})); Q = B.gen()
        ops = []
        if fam == 'polymult':      # h and p(x) h: a class of dimension 2 or 3, plus maybe another
            c = QQ(rng.choice([1, -1, 2, 3, -2])); gam = rng.choice([0, 1, -1, 2])
            a, b = rp(rng.randint(0, 2)), rp(rng.randint(0, 2))
            ops.append(hyp(B, c, gam, a, b))
            for _ in range(rng.choice([1, 2])):
                p = rp(rng.randint(1, 2)) * x ** rng.randint(0, 2)
                ops.append(hyp(B, c, gam, a * p(g * x), b * p))
            if rng.random() < 0.5: ops.append(hyp(B, QQ(rng.choice([5, -3, 7])), rng.choice([0, 1, -2]), rp(1), rp(1)))
        elif fam == 'samelocal':   # same (gamma, phi) at 0 and at oo, different finite singularities
            c = QQ(rng.choice([1, -1, 2, 3])); gam = rng.choice([0, 1, -1, 2, -2])
            dat = []
            for _ in range(rng.choice([2, 3])):
                s = QQ(rng.choice([1, 2, 3, -1, -2])); u = QQ(rng.choice([1, 2, 3, 5, -1]))
                v = QQ(rng.choice([1, 2, 3, 5, -1, 7])); dat.append((u, v, s))
            uv = dat[0][0] / dat[0][1]
            ops = [hyp(B, c, gam, 1 + s * u * x, 1 + s * (u / uv) * x) for (u, v, s) in dat]
        else:                      # 'slopes': different x^gamma at 0 and oo, q-shifted phi's, big lclm
            for _ in range(rng.choice([3, 4])):
                gam = rng.choice([0, 1, 2, -1, -2, 3])
                a = rp(rng.randint(0, 3)) * x ** rng.randint(0, 2); b = rp(rng.randint(0, 3))
                c = QQ(rng.choice([1, -1, 2])) * g ** rng.randint(-2, 2)
                ops.append(hyp(B, c, gam, a, b))
        try:
            L = ops[0].lclm(*ops[1:])
            if rng.random() < 0.6: L = (rp(rng.randint(0, 2)) * Q ** rng.randint(1, 2) + rp(1) * x ** rng.randint(0, 2)) * L
        except Exception: continue
        yield g, B, L, ops


def polymult(seed, trials): return _adv('polymult', seed, trials)
def samelocal(seed, trials): return _adv('samelocal', seed, trials)
def slopes(seed, trials): return _adv('slopes', seed, trials)


def overlap(Fs):
    """(total dimension of the returned classes, order of the lclm of everything returned, largest class)."""
    fs = [f for grp in Fs for f in grp]
    rk = 0 if not fs else (fs[0] if len(fs) == 1 else fs[0].lclm(*fs[1:])).order()
    return len(fs), rk, max([len(grp) for grp in Fs], default=0)


def stress(cases, budget=None):
    t0 = time.time(); n = miss = inexact = over = big = 0
    for fam, seed, trials in cases:
        for g, B, L, ops in fam(seed, trials):
            if budget and time.time() - t0 > budget: return n, miss, inexact, over, big
            n += 1
            try:
                Fs = L.right_factors(order=1)
                allf, exact = found_all(L, ops, B, Fs)
                tot, rk, mx = overlap(Fs)
            except Exception as ex: print("    exception q=%s: %s" % (g, ex)); miss += 1; continue
            if not allf: miss += 1; print("    MISSED a known factor: q=%s ops=%s" % (g, ops))
            if not exact: inexact += 1; print("    returned a non-factor: q=%s L=%s" % (g, L))
            if rk < tot: over += 1; print("    overlapping classes (dims %d, rank %d): q=%s ops=%s" % (tot, rk, g, ops))
            if mx > 1: big += 1
    return n, miss, inexact, over, big


if __name__ == '__main__':
    full = '--full' in sys.argv
    print("ore_patch on ore_algebra %s" % ore_patch.ORE_VERSION)

    print("regression")
    B = OreAlgebra(Rx, ('Q', {x: 2 * x}, {})); Q = B.gen()
    L = (Q - 3 * x).lclm(Q - 5 * x)
    F = L.right_factors()
    ok(sorted(str(g[0]) for g in F) == ['Q - 3*x', 'Q - 5*x'], "(Q-3x).lclm(Q-5x) at q=2: right factors %s" % F)
    QOp._local_data_at_special_points, QOp.right_factors = STOCK
    try: F0 = L.right_factors()
    finally: QOp._local_data_at_special_points, QOp.right_factors = PATCHED
    ok(F0 == [], "unpatched ore_algebra 0.5 on the same operator: %s (the bug the patch fixes)" % F0)

    print("regression: a class of dimension 3 and a fourth factor (q = 5)")
    B5 = OreAlgebra(Rx, ('Q', {x: 5 * x}, {})); Q5 = B5.gen()
    ops5 = [(4 - x) * Q5 - 6 * x ** 2, (2 * x ** 2 - 11 * x + 12) * Q5 + 60 * x ** 3 - 18 * x ** 2,
            (-4 * x ** 5 + 16 * x ** 4 - 3 * x ** 3 + 12 * x ** 2) * Q5 - 15000 * x ** 6 - 450 * x ** 4, (3 * x - 4) * Q5 - 7 * x + 21]
    L5 = ((x ** 2 + 3 * x - 3) * Q5 ** 2 - 4 * x + 3) * ops5[0].lclm(*ops5[1:])
    F5 = L5.right_factors(); allf, exact = found_all(L5, ops5, B5, F5); tot, rk, mx = overlap(F5)
    ok(allf and exact and tot == rk == 4 and mx == 3, "all 4 known factors found, classes of total dimension %d, rank %d, "
       "largest %d (the first patch lost (3x-4)Q-7x+21)" % (tot, rk, mx))

    print("ore_algebra 0.5 doctests (q = 2)")
    C = OreAlgebra(Rx, ('Qx', {x: 2 * x}, {})); Qx = C.gen()
    for Lt, want in [(((2*x+3)*Qx - (8*x+3)).lclm(x*Qx-2*(x+5)), ['(x + 3/2)*Qx - 4*x - 3/2', 'x*Qx - 2*x - 10']),
                     ((((2*x-1)*Qx-(x-1)).lclm(Qx-(x-3))), ['(x - 1/2)*Qx - 1/2*x + 1/2', 'Qx - x + 3']),
                     ((((2*x-1)*Qx-(x-1))*(Qx-(x-3))), ['Qx - x + 3']),
                     ((((2*x-1)*Qx-(x-1))*(x**2*Qx-(x-3))), ['x^2*Qx - x + 3'])]:
        got = sorted(str(f) for grp in Lt.right_factors() for f in grp)
        ok(got == sorted(want), "%s -> %s" % (want, got))

    print("guard: q must be 2, 3 or 5")
    for bad in (QQ(3) / 2, QQ(7), QQ(1) / 2, QQ(-2)):
        Bb = OreAlgebra(Rx, ('Q', {x: bad * x}, {})); Qb = Bb.gen()
        try: (Qb - 3 * x).lclm(Qb - 5 * x).right_factors(); ok(False, "q = %s refused" % bad)
        except ValueError: ok(True, "q = %s refused" % bad)

    print("stress (%s)" % ('full: 4 x 80 + 6 x 40 + 3 x 3 x 60 draws' if full else 'sample'))
    cases = ([(family1, s, 80) for s in (7, 11, 13, 17)] + [(family2, s, 40) for s in (1, 2, 3, 4, 5, 6)]
             + [(f, s, 60) for f in (polymult, samelocal, slopes) for s in (1, 2, 3)]) if full \
        else [(family1, 7, 40), (family2, 1, 15), (polymult, 1, 25), (slopes, 1, 8)]
    t = time.time(); n, miss, inexact, over, big = stress(cases)
    ok(miss == 0 and inexact == 0 and n > 0, "%d operators: %d with a missed known right factor, %d with a returned "
       "non-factor; %d with a class of dimension > 1, %d with overlapping classes (%.0fs)"
       % (n, miss, inexact, big, over, time.time() - t))

    print("\n%s" % ("all ore_patch tests pass" if not fails else "FAILED: %d check(s)" % len(fails)))
    sys.exit(1 if fails else 0)
