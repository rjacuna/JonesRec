"""The same identities as test_identities.py, but symbolically in the Kauffman variable A.

test_identities.py evaluates at random points of a 31-bit field, which makes a failure improbable rather than
impossible.  Here every check is done over Q(A) with rational-function arithmetic, so for the labels and colours it
covers each one is a theorem, not a probability.  (It is still finitely many colours: a statement for ALL colours needs
an induction, which is mathematics rather than computation.)  It is far slower, hence the small colours.

    sage -python skein/test_identities_exact.py [colours...]
"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sage.all import ZZ
import recoupling as ex
from recoupling import R, A, qint, Delta, theta, recouple, twist, admissible, ColouredBraid, markov_closure

colours = [int(x) for x in sys.argv[1:]] or [1, 2, 3]
ok_all = True
def report(name, ok, detail=''):
    global ok_all; ok_all &= bool(ok)
    print("  %-56s %s%s" % (name, 'ok' if ok else 'FAILED', (' ' + detail) if detail else ''), flush=True)

print("engine identities over Q(A), exactly; colours %s" % colours)
t0 = time.time()

# ---- quantum integers and loop values
report("[1] = 1 and [2] = A^2 + A^-2", qint(1) == R(1) and qint(2) == A ** 2 + A ** -2)
report("[n+1] = (A^2 + A^-2)[n] - [n-1] for n <= 10",
       all(qint(n + 1) == (A ** 2 + A ** -2) * qint(n) - qint(n - 1) for n in range(1, 11)))
report("Delta_n = (-1)^n [n+1] for n <= 10", all(Delta(n) == (-1) ** n * qint(n + 1) for n in range(11)))

# ---- theta
ok = True
for (a, b, c) in [(2, 2, 0), (2, 4, 2), (4, 4, 4), (6, 4, 2), (3, 3, 4), (5, 3, 2)]:
    if not admissible(a, b, c): continue
    vals = [theta(x, y, z) for (x, y, z) in ((a, b, c), (b, a, c), (a, c, b), (c, b, a), (b, c, a), (c, a, b))]
    ok &= all(v == vals[0] for v in vals[1:])
report("theta symmetric in its three labels", ok)
report("theta(a, a, 0) = Delta_a", all(theta(a, a, 0) == Delta(a) for a in range(0, 7)))

# ---- twist
ok = all(twist(n, n, c, 1) * twist(n, n, c, -1) == R(1)
         for n in colours for c in range(0, 2 * n + 1, 2) if admissible(n, n, c))
report("twist(+) * twist(-) = 1", ok)

# ---- the 6j inverse relation the modular engine's sigma_2 is built on
for n in colours:
    bad = 0; tested = 0
    for (x, z) in {(n, n), (n, 3 * n), (2 * n, n), (n, abs(3 * n - 2))}:
        ys = [y for y in range(abs(x - n), x + n + 1) if admissible(x, n, y) and admissible(y, n, z)]
        es = [e for e in range(0, 2 * n + 1) if admissible(n, n, e) and admissible(x, e, z)]
        if not ys or not es: continue
        tested += 1
        w = {e: theta(x, e, z) * theta(n, n, e) / Delta(e) for e in es}
        D = {y: Delta(y) / (theta(x, n, y) * theta(y, n, z)) for y in ys}
        for y in ys:
            for y2 in ys:
                s = sum(recouple(x, n, y, n, z, e) * w[e] * recouple(x, n, y2, n, z, e) for e in es) * D[y2]
                if s != (R(1) if y == y2 else R(0)): bad += 1
    report("colour %d: 6j inverse relation, %d label pairs" % (n, tested), bad == 0, '' if not bad else '%d entries' % bad)

# ---- the braid relations, symbolically
for n in colours:
    B = ColouredBraid(3, n); bad = 0; tested = 0
    for t in B.trees():
        v = {t: R(1)}; tested += 1
        a1 = B.act(B.act(B.act(v, 1, 1), 2, 1), 1, 1)
        a2 = B.act(B.act(B.act(v, 2, 1), 1, 1), 2, 1)
        if a1 != a2: bad += 1
        inv = B.act(B.act(v, 2, 1), 2, -1)
        if inv != v: bad += 1
    report("colour %d: s1 s2 s1 = s2 s1 s2 and s s^-1 = 1 on %d trees" % (n, tested), bad == 0, '' if not bad else '%d failures' % bad)

# ---- Markov moves
for n in colours:
    beta = [1, 1, -2, 1]; gamma = [2, -1]
    conj = gamma + beta + [-g for g in reversed(gamma)]
    report("colour %d: closure invariant under conjugation" % n,
           markov_closure(beta, 3, n) == markov_closure(conj, 3, n))
    beta2 = [1, 1, 1]
    for s in (1, -1):
        c2 = markov_closure(beta2, 2, n); c3 = markov_closure(beta2 + [s * 2], 3, n)
        fac = (-1) ** n * A ** (s * (n * n + 2 * n))
        report("colour %d: stabilisation by sigma^%+d is the framing factor" % (n, s), c3 == c2 * fac)

# ---- the unknot
report("unknot closure = Delta_n", all(markov_closure([], 1, n) == Delta(n) for n in colours))

print("\n%s (%.0fs)" % ("all identities hold exactly over Q(A)" if ok_all else "SOME IDENTITIES FAILED", time.time() - t0))
sys.exit(0 if ok_all else 1)
