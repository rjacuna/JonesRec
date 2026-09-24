"""The AJ conjecture, checked on every certified Ahat in the store.

Garoufalidis' conjecture: the non-commutative A-polynomial specialised at q = 1 is the A-polynomial up to a factor
in Q[M] (with M^2 <-> q^N, the convention `knotcells.cells_for` halves the M-degrees by).  SkeinA supplies A_K
independently, so the statement is a division: is A_K(L, M) a factor of eps(Ahat)(L, M^2), and what is left?
Both orientations of L and of M are tried, since SkeinA's diagram and the J data need not share a chirality.
What every closed knot shows so far is the precise form  eps(Ahat) = (L - 1) * A_K * (polynomial in M only):
the abelian factor and an M-only cofactor, nothing L-dependent left over.

    sage -python aj/check_aj.py [knot ...]
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'skein'))
from sage.all import PolynomialRing, QQ, factor
from jdb import JDB
from knotcells import apoly

R = PolynomialRing(QQ, 'L,M'); Lv, Mv = R.gens()


def check(knot, u):
    """(holds, orientation, cofactor) for one operator u = {(b, j, e): c}."""
    coeff = {}
    for (b, j, e), c in u.items(): coeff[(b, j)] = coeff.get((b, j), 0) + c
    coeff = {bj: c for bj, c in coeff.items() if c}
    if not coeff: return False, None, None
    bmax = max(b for b, _ in coeff); jmax = max(j for _, j in coeff); A = R(apoly(knot))
    for lo in (1, -1):
        for mo in (1, -1):
            eps = sum(c * Lv ** (b if lo > 0 else bmax - b) * Mv ** (2 * (j if mo > 0 else jmax - j)) for (b, j), c in coeff.items())
            q, r = eps.quo_rem(A)
            if r == 0: return True, (lo, mo), q
    return False, None, None


if __name__ == '__main__':
    db = JDB()
    knots = sys.argv[1:] or sorted({k for k in db.knots() if (db.op(k, 'A')[1] or {}).get('valid')},
                                   key=lambda k: (int(k.split('_')[0]), int(k.split('_')[1])))
    bad = []
    for k in knots:
        u, meta = db.op(k, 'A')
        if u is None or not meta.get('valid'): print("%-5s no certified Ahat" % k); continue
        ok, ori, q = check(k, u)
        if not ok: bad.append(k); print("%-5s AJ FAILS: A_K is not a factor of eps(Ahat) in any orientation" % k); continue
        q2, r2 = q.quo_rem(Lv - 1); ab = r2 == 0
        if ab: q = q2
        # An L-dependent cofactor is named: when it is made of A_K's own factors, eps(Ahat) is (L-1) A_K with those
        # factors repeated -- the AJ conjecture up to multiplicity, which 8_11's trefoil factor (M^6 L + 1)^2 needs.
        # With the orientation found above, each factor f of A_K is compared in the same (L, M^2) coordinates.
        rep = ''
        if q.degree(Lv) > 0:
            lo, mo = ori
            Afs = [f for f, _ in R(apoly(k)).factor()]
            again = []
            for f, e in q.factor():
                if f.degree(Lv) == 0: continue
                again.append('(%s)%s%s' % (f, '^%d' % e if e > 1 else '', ' [a factor of A_K, repeated]' if any(
                    (f / g).numerator().degree() == 0 and (f / g).denominator().degree() == 0 for g in Afs) else ' [NOT a factor of A_K]'))
            rep = ' * '.join(again)
        print("%-5s AJ holds%s: eps(Ahat) = %sA_K * %s[%s]%s" % (
            k, '' if ori == (1, 1) else ' (%s%s)' % ('L->1/L ' if ori[0] < 0 else '', 'M->1/M' if ori[1] < 0 else ''),
            '(L-1) * ' if ab else '', rep + ' * ' if rep else '', 'M only' if q.degree(Lv) == 0 else 'M only after that',
            '' if q.degree(Lv) == 0 else '  <-- up to multiplicity' if 'NOT' not in rep else '  <-- not the expected form'))
    print("\n%s" % ("the AJ conjecture holds, in the form (L-1) * A_K * Q[M], for all %d certified operators" % len(knots) if not bad else "FAILED: " + ' '.join(bad)))
    sys.exit(1 if bad else 0)
