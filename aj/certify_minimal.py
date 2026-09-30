"""Is a certified Ahat the MINIMAL annihilator of J?  The solver finds the smallest box holding an operator, which is
not a proof of minimal order: a lower-order annihilator of a different shape, or of higher degree, lies outside every
box it looked at.  This certifies what can be certified, per knot.

Over K = Q(q, q^N) the annihilators of J form a left principal ideal, so if Ahat (order r) is not minimal then
Ahat = Y * A_min with Y of order >= 1.  Two tests, one per gap:

  order r - 1, ANY degree.  If A_min had order r - 1, Y would be an order-1 LEFT factor of Ahat and A_min its right
      cofactor.  Specialised at q = g, the order-1 left factors are the adjoint's order-1 right factors, i.e. its
      q-hypergeometric solutions, which ore_algebra finds completely (van Hoeij-style local data, so the search stays
      small even when the leading and trailing coefficients have many factors).  For each left factor X the right
      cofactor R is computed, Ahat = X * R is checked exactly, and R is applied to the honest J values at q = g: if
      no R kills J, J has no annihilator of order r - 1 at q = g.  A generic one would specialise to one (clear its
      denominators, make it primitive over Z[q]), so this also excludes it over Q(q).  Each X is typed by the
      q -> 1 limit of its ratio -a/b (X = a + b E): a degree difference delta in x = q^N and a sign give
      eps(X) ~ L - (sign) M^delta, so an X carrying the abelian factor shows up as L - 1.
  orders < r, bounded degree (EVIDENCE, not a proof).  One nullspace at a point for an order-(r - 1) RECTANGLE box,
      every cell (b, j) with b <= r - 1 and 0 <= j <= span: it holds every operator of order <= r - 1 whose q^N-degree
      span is at most `span`, of any shape, so dimension 0 excludes them all.  Inside Ahat's own degree span this adds
      nothing: the solver's one-dimensional kernel at order r already excludes every lower-order operator in its box
      (it would be a second kernel vector).  What the rectangle adds is the part beyond that span, and that is not a
      proof of minimality: a right factor A_min of Ahat = Y * A_min can have LARGER q^N-degree than Ahat, because Y can
      cancel apparent singularities of A_min (desingularization; Chen, Jaroschek, Kauers, Singer, ISSAC 2013, for
      Ore operators including q-shifts).  Lower orders at unbounded degree remain open unless the cofactors are
      irreducible (8_11: an annihilator of order m <= r - 2 would force R to have a right factor of order m - 1; see
      NOTES.md 10.3).

Status per knot: 'MINIMAL (certified)' when every lower order is excluded at any degree, i.e. r <= 2 (the only lower
order is r - 1) and the factor test excludes it at every q tried; 'order r-1 certified, lower orders bounded-degree
evidence' when the factor test and the rectangle both pass for r >= 3; 'CHECK' otherwise.

Nothing here changes the store; results go to out/certify_minimal/<knot>.json and a summary line per knot.

    sage -python aj/certify_minimal.py [KNOT ...] [--q 2,3] [--span-factor 2] [--no-probe] [--no-factor]
"""
import sys, os, json, time, argparse
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'skein'))
from sage.all import QQ, PolynomialRing
from ore_algebra import OreAlgebra
import qhsolve as qh
from jdb import JDB
from qholo import load_J, load_recC, JonesSequence

OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'out', 'certify_minimal')


def operator_at(u, g):
    """Ahat specialised at q = g, as an ore_algebra q-recurrence operator in x = q^N (coefficients over Q)."""
    Rx = PolynomialRing(QQ, 'x'); x = Rx.gen()
    A = OreAlgebra(Rx, ('Q', {x: g * x}, {})); E = A.gen()
    order = max(b for (b, j, e) in u); emin = min(e for (b, j, e) in u)
    co = [Rx(0)] * (order + 1)
    for (b, j, e), c in u.items(): co[b] += c * g ** (e - emin) * x ** j
    return sum(co[b] * E ** b for b in range(order + 1))


def apply_op(op, s, g):
    cs = [op[i] for i in range(op.order() + 1)]
    return [sum(cs[i](g ** k) * s[k + i] for i in range(len(cs))) for k in range(len(s) - op.order())]


def eps_type(X, g):
    """(delta, sign): the q -> 1 limit of X = a + b E is b(M) (L - sign * M^delta) up to M-factors."""
    r = -(X[0] / X[1])
    num, den = r.numerator(), r.denominator()
    delta = num.degree() - den.degree()
    lc = QQ(num.leading_coefficient() / den.leading_coefficient())
    return int(delta), (1 if lc > 0 else -1)


def factor_test(u, J, g):
    L = operator_at(u, g)
    s = [sum(QQ(c) * g ** e for e, c in Jn.items()) for Jn in J]
    sane = all(v == 0 for v in apply_op(L, s, g))
    t = time.time()
    F = L.adjoint().right_factors(order=1)
    F = [f[0] if isinstance(f, list) else f for f in F]
    out = {'q': str(g), 'sane': sane, 'left_factors': [], 'seconds': 0.0}
    for f in F:
        G, rem = L.adjoint().quo_rem(f)
        R = G.adjoint(); X, rem2 = L.quo_rem(R)
        h = apply_op(R, s, g)
        delta, sign = eps_type(X, g)
        out['left_factors'].append({
            'exact': bool(rem == 0 and rem2 == 0 and X.order() == 1 and R.order() == L.order() - 1),
            'R_degree': int(max((R[i].numerator().degree() if hasattr(R[i], 'numerator') else R[i].degree()) for i in range(R.order() + 1))),
            'R_kills_J': all(v == 0 for v in h), 'windows': len(h),
            'eps_X': 'L - %s%s' % ('' if sign > 0 else '-', '1' if delta == 0 else 'M^%d' % delta)})
    out['seconds'] = time.time() - t
    out['order_r_minus_1_excluded'] = sane and all(lf['exact'] and not lf['R_kills_J'] for lf in out['left_factors'])
    return out


def rectangle_probe(knot, order, span, primes):
    J, meta = load_J(knot); rec = load_recC(knot) if os.path.exists('out/qholo/%s_recC.json' % knot) else None
    cells = [(b, j) for b in range(order + 1) for j in range(span + 1)]
    nrows = len(cells) + qh.NUSE_EXTRA
    seq = JonesSequence(knot, J, meta, rec, 4, nrows + order + 2)
    if nrows + order + 2 > len(J) and rec is None: return None
    return [qh.probe_dim(seq.at, cells, p, nrows) for p in primes]


def certify(knot, qs, span_factor, probe=True, factor=True):
    u, meta = JDB().op(knot, 'A')
    if u is None or not meta.get('valid'): return None
    r = max(b for (b, j, e) in u); d = max(j for (b, j, e) in u) - min(j for (b, j, e) in u)
    J, _ = load_J(knot)
    res = {'knot': knot, 'order': r, 'qN_degree': d, 'honest': len(J)}
    if factor: res['factor_tests'] = [factor_test(u, J, QQ(g)) for g in qs]
    if probe and r >= 3:                         # at r = 2 the only lower order, 1 = r - 1, is the factor test's
        span = max(int(span_factor * d), d + 20)
        res['rectangle'] = {'order': r - 1, 'span': span, 'dims': rectangle_probe(knot, r - 1, span, qh.PRIMES[:2]),
                            'kind': 'evidence: bounded q^N-degree span, not a proof of minimality'}
    fac_ok = bool(res.get('factor_tests')) and all(ft['order_r_minus_1_excluded'] for ft in res['factor_tests'])
    rect = res.get('rectangle')
    rect_ok = rect is not None and rect['dims'] is not None and all(x == 0 for x in rect['dims'])
    if r <= 1: res['status'] = 'minimal (certified: order 1)'
    elif r == 2 and fac_ok: res['status'] = 'minimal (certified: order 1 excluded at any degree)'
    elif fac_ok and rect_ok: res['status'] = 'order r-1 certified; orders <= r-2 excluded only up to span %d (evidence)' % rect['span']
    elif fac_ok and not probe: res['status'] = 'order r-1 certified; orders <= r-2 not tested'
    else: res['status'] = 'check'
    res['certified_minimal'] = res['status'].startswith('minimal')
    return res


def summary(res):
    k, r = res['knot'], res['order']
    parts = []
    for ft in res.get('factor_tests', []):
        lfs = ft['left_factors']
        if not ft['sane']: parts.append("q=%s: Ahat does NOT kill the honest values -- check the operator" % ft['q']); continue
        if not lfs: parts.append("q=%s: no order-1 left factor" % ft['q'])
        else:
            parts.append("q=%s: %d left factor(s) [%s], %s" % (ft['q'], len(lfs), ', '.join('eps(X)=%s, R deg %d' % (lf['eps_X'], lf['R_degree']) for lf in lfs),
                         'no cofactor kills J' if ft['order_r_minus_1_excluded'] else 'A COFACTOR KILLS J: NOT MINIMAL'))
    rect = res.get('rectangle')
    if rect: parts.append("evidence: order <= %d, span <= %d: dims %s" % (rect['order'], rect['span'], rect['dims']))
    st = res.get('status', 'check')
    ok = st != 'check'
    label = 'MINIMAL (certified)' if res.get('certified_minimal') else ('r-1 certified, rest evidence' if ok else 'CHECK')
    return "%-5s order %2d  %-29s|  %s" % (k, r, label, ';  '.join(parts)), ok


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('knots', nargs='*')
    ap.add_argument('--q', default='2,3'); ap.add_argument('--span-factor', type=float, default=2.0)
    ap.add_argument('--no-probe', action='store_true'); ap.add_argument('--no-factor', action='store_true')
    a = ap.parse_args()
    db = JDB()
    if a.knots: knots = a.knots
    else:                                        # smallest operators first, straight from the operator store
        import sqlite3
        con = sqlite3.connect(os.path.join(os.path.dirname(OUT), 'jonesrec_ops.sqlite'))
        knots = [k for k, in con.execute("SELECT knot FROM ops WHERE kind='A' AND valid=1 GROUP BY knot ORDER BY MIN(terms)")]
    os.makedirs(OUT, exist_ok=True)
    bad = []; cert = []; evid = []
    for k in knots:
        t = time.time()
        res = certify(k, [int(g) for g in a.q.split(',')], a.span_factor, not a.no_probe, not a.no_factor)
        if res is None: print("%-5s no certified Ahat" % k, flush=True); continue
        res['seconds'] = time.time() - t
        json.dump(res, open(os.path.join(OUT, '%s.json' % k), 'w'), indent=1)
        line, ok = summary(res)
        print(line + "  (%.0fs)" % res['seconds'], flush=True)
        if not ok: bad.append(k)
        elif res.get('certified_minimal'): cert.append(k)
        else: evid.append(k)
    print("\ncertified minimal (every lower order excluded at any degree): %s" % (' '.join(cert) or '-'))
    print("order r-1 certified, lower orders only bounded-degree evidence: %s" % (' '.join(evid) or '-'))
    if bad: print("CHECK: " + ' '.join(bad))
