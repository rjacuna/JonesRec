"""The AJ conjecture, checked on every certified Ahat in the store.

Garoufalidis' conjecture: the non-commutative A-polynomial specialised at q = 1 is the A-polynomial up to a factor
in Q[M] (with M^2 <-> q^N, the convention `knotcells.cells_for` halves the M-degrees by).  SkeinA supplies A_K
independently, so the statement is a division: is A_K(L, M) a factor of eps(Ahat)(L, M^2), and what is left?
Both orientations of L and of M are tried, since SkeinA's diagram and the J data need not share a chirality.
What every closed knot shows so far is the precise form  eps(Ahat) = (L - 1) * A_K * (polynomial in M only):
the abelian factor and an M-only cofactor, nothing L-dependent left over.

    sage -python aj/check_aj.py [knot ...] [--show]     # --show: eps(Ahat) factored over Z[M, L] (aj/pretty.py)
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


def describe(knot, ori, q):
    """(text, form) for a knot whose A_K divides eps(Ahat) with cofactor q: form is 'squarefree' when the cofactor is
    (L-1) times a polynomial in M -- Garoufalidis' form with A_K squarefree as CCGLS define it -- 'multiplicity' when
    the rest is made of A_K's own factors, repeated (8_11: its trefoil factor M^6 L + 1 occurs twice in eps(Ahat),
    once in A_K, three times in SkeinA's generic fibre), and 'other' when an L-dependent factor that is not A_K's is
    left over."""
    q2, r2 = q.quo_rem(Lv - 1); ab = r2 == 0
    if ab: q = q2
    rep, form = '', 'squarefree'
    if q.degree(Lv) > 0:
        Afs = [f for f, _ in R(apoly(knot)).factor()]
        again = []; form = 'multiplicity'
        for f, e in q.factor():
            if f.degree(Lv) == 0: continue
            mine = any((f / g).numerator().degree() == 0 and (f / g).denominator().degree() == 0 for g in Afs)
            if not mine: form = 'other'
            again.append('(%s)%s%s' % (f, '^%d' % e if e > 1 else '', ' [a factor of A_K, repeated]' if mine else ' [NOT a factor of A_K]'))
        rep = ' * '.join(again)
    text = "AJ holds%s: eps(Ahat) = %sA_K * %s[%s]%s" % (
        '' if ori == (1, 1) else ' (%s%s)' % ('L->1/L ' if ori[0] < 0 else '', 'M->1/M' if ori[1] < 0 else ''),
        '(L-1) * ' if ab else '', rep + ' * ' if rep else '', 'M only' if form == 'squarefree' else 'M only after that',
        {'squarefree': '', 'multiplicity': '  <-- up to multiplicity', 'other': '  <-- not the expected form'}[form])
    return text, form


if __name__ == '__main__':
    db = JDB()
    show = '--show' in sys.argv; sys.argv = [x for x in sys.argv if x != '--show']
    knots = sys.argv[1:] or sorted({k for k in db.knots() if (db.op(k, 'A')[1] or {}).get('valid')},
                                   key=lambda k: (int(k.split('_')[0]), int(k.split('_')[1])))
    bad = []; forms = {}
    for k in knots:
        u, meta = db.op(k, 'A')
        if u is None or not meta.get('valid'): print("%-5s no certified Ahat" % k); continue
        ok, ori, q = check(k, u)
        if not ok: bad.append(k); print("%-5s AJ FAILS: A_K is not a factor of eps(Ahat) in any orientation" % k); continue
        text, form = describe(k, ori, q); forms[form] = forms.get(form, []) + [k]
        print("%-5s %s" % (k, text))
        if show:
            from pretty import pretty
            print("      " + pretty(u, 'A', 'EQ', k, q1=True, vars='ML', orient=ori))
    print("\n%d of %d certified operators satisfy AJ in the form (L-1) * A_K * Q[M] with A_K squarefree" % (len(forms.get('squarefree', [])), len(knots)))
    if forms.get('multiplicity'): print("%d satisfy it up to multiplicity, a factor of A_K repeated in eps(Ahat): %s" % (len(forms['multiplicity']), ' '.join(forms['multiplicity'])))
    if forms.get('other'): print("%d leave an L-dependent factor that is not A_K's: %s" % (len(forms['other']), ' '.join(forms['other'])))
    if bad: print("FAILED (A_K does not divide eps(Ahat)): " + ' '.join(bad))
    sys.exit(1 if bad or forms.get('other') else 0)
