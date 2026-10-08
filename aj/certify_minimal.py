"""Conditional factor exclusions for a candidate Ahat. The solver finds the smallest box holding an operator, which is
not a proof of minimal order: a lower-order annihilator of a different shape, or of higher degree, lies outside every
box it looked at. This computes conditional order exclusions using the procedure of Garoufalidis and Koutschan
(Irreducibility of q-difference operators and the knot 7_4, AGT 13 (2013) 3261-3286; NOTES.md section 11).

Over K = Q(q, x), x = q^N, the annihilators of J form a principal left ideal K[Q] A_min, so if Ahat (order r) is not
minimal then Ahat = Y A_min with ord A_min = m < r: A_min is a RIGHT factor of Ahat that kills J.  Every m in 0..r-1
has to be excluded.  The degree of A_min never enters any step below, so desingularisation (a right factor of larger
q^N-degree than Ahat) is covered.

  Specialisation at q = g.  All searches run on Ahat_g, Ahat at q = g, over Q(x).  If lc(Ahat) and tc(Ahat) do not
      vanish at q = g (checked and recorded), a factorisation Ahat = Y A_min over Q(q, x), with Y, A_min made
      primitive with respect to (q - g) (completely prime in Q[q, x][Q]; the quotient is a domain), specialises to
      Ahat_g = Y_g A_g with the same orders, and A_g kills J_g, which is not zero.  So one q = g suffices; a second is a
      cross-check.  g must be 2, 3 or 5: the right-factor search is only trusted there (aj/ore_patch.py).
  q -> 1 (GK Lemma 4.2, Prop. 4.3).  v = the (q-1)-adic valuation.  GK's hypothesis: P(1, M, L) is well defined and
      a_0(1, M) a_r(1, M) != 0, i.e. after dividing out the content (q-1)^vmin, every coefficient a_b has v >= 0 and
      v(a_0) = v(a_r) = 0: the Newton polygon at q = 1 is the horizontal segment [0, r] x 0.  Then by Lemma 4.2
      (Newton polygons add under products) every factorisation Ahat = Y G reduces to eps(Ahat) = eps(Y) eps(G) in
      Q(M)[L] with deg_L eps(G) = ord G.  So ord A_min is the L-degree of a divisor of eps(Ahat): a subset sum of the
      L-degrees of its irreducible factors over Q (with multiplicity).  Only these ADMISSIBLE orders are searched.
      (Here M = x = q^N; aj/check_aj.py's M^2 convention is used only for recording the AJ orientation.)
  order 0.  An order-0 annihilator would make J_g eventually zero; running Ahat_g backwards from a zero tail gives zero
      at every index past the last root g^k of tc(Ahat_g), so one nonzero honest value there excludes it.
  order 1, ANY degree.  An order-1 A_g is an order-1 right factor of Ahat_g with J_g as a solution: J_g would lie in the
      span of one class of q-hypergeometric solutions returned by right_factors(order=1).  Every class (a basis of a
      space of first-order right factors) is tested whole: the lclm of its basis must not kill J_g.
  order r-1, ANY degree.  Y_g would be an order-1 LEFT factor, i.e. an order-1 right factor of the adjoint.  For each
      class (it must be one-dimensional: a larger class is a projective family of left factors and is flagged, not
      silently reduced to its first member) the cofactor R (Ahat_g = X R) is applied to J_g; it must not vanish
      past its window (below).
      Each X is typed by eps(X) ~ L - (sign) M^delta; the abelian factor shows up as L - 1.
  orders 2..r-2, ANY degree (GK Thm 4.8).  Take one left factor X whose cofactor R has R J_g = h != 0.  In the module
      D / D A_g, D R [1] is nonzero and killed by X, so gcrd(A_g, R) has order m - 1: R has a right factor G of
      order k = m - 1.  The Casoratian of a basis of Sol(G) is q-hypergeometric, so the exterior power ext^k R has an
      order-1 right factor; equivalently, R = H G with ord H = n - k (n = r - 1) makes ext^(n-k) of the adjoint R*
      have one.  The smaller of the two is built (ore_algebra's exterior_power, capped at binomial(n, k) <= --ext-cap,
      default 21, and --ext-seconds) and searched; no order-1 right factor excludes m.  k = 1 is Ahat_g's own
      order-1 search when that found nothing.  Without such an X the same is done with Ahat_g itself and k = m.
      Admissible orders beyond the cap are reported OPEN, not excluded.
  Windows.  "does not kill J_g" is a statement about the whole tail of a sequence v (v = (E - a) J_g at order 1,
      v = R J_g at order r - 1 and for the cofactor used at orders 2..r-2), and the honest values are finitely many.
      v satisfies Q v = 0 with Q the left quotient (Ahat_g = Q P, P the tested factor; Q cleared of denominators), so
      a zero tail runs backwards to zero at every index past the last root g^k of tc(Q).  A nonzero value counts only
      past that index (lean/JonesRec/Ore/Seq.lean, germ_ne_zero_of_window); before 2026-09-30 any nonzero value
      counted.  A factor with nonzero values only before its window excludes nothing and is flagged.

Everything rests on right_factors(order=1) being complete.  ore_algebra 0.5's q-case function is NOT (it misses
factors whose local data at 0 or oo has x^gamma growth; up to 2026-09-30 this script used it unpatched, so its
earlier "no factor found" verdicts were unproven); aj/ore_patch.py fixes it at run time and refuses other versions.
A first version of the patch also lost factors after a find that returned nested classes (count-based pruning; fixed
the same day).  As a guard, a search that returned a class of dimension > 1, or classes whose lclm has order below
their total dimension (overlap), does not exclude anything: the knot is flagged CHECK.  A search that returned nothing
is not affected (the pruning only acts after a find).

The store's valid flag and the checks below concern finite windows, not all-index annihilation. This script has no
verifier for the latter. Status per knot: 'CONDITIONAL (annihilation unproved)' when every admissible order m < r
(0 included) is excluded at some q = g whose specialisation hypotheses hold; 'open orders {...}' otherwise.
All exclusions below are conditional on Ahat annihilating the actual sequence (the minimal order is not any of the excluded
ones: "not r - 1" means no right factor of order r - 1 kills J, not "no annihilator of order r - 1" -- left multiples
Q^j A_min of a lower-order A_min are annihilators of order r - 1 that do not divide Ahat on the right); 'CHECK' when
Ahat_g does not kill the honest values, a factor kills them, or a search returned a class that is not one-dimensional
or overlapping classes.
  Evidence, not proof: the order-(r-1) rectangle probe (one nullspace at a point for every operator of order <= r-1
and q^N-degree span <= span, of any shape), kept as before.

--kind C runs the same procedure on rec_C, the recursion of the Habiro coefficients C(k) (out/qholo/<knot>_recC.json,
the store's kind 'C'), with C(k) at q = g obtained exactly from the honest J values by the Habiro transform
J(N) = sum_{k<N} C(k) sigma_k(N), sigma_k(N) = prod_{j=1..k} (q^N + q^-N - q^j - q^-j), and x = q^k.

Nothing here changes the store; results go to out/certify_minimal/<knot>.json (<knot>_C.json for rec_C) and a summary
line per knot.

    sage -python aj/certify_minimal.py [KNOT ...] [--q 2,3] [--kind A|C] [--span-factor 2] [--no-probe] [--no-factor]
                                       [--no-eps] [--no-ext] [--ext-cap 21] [--ext-seconds 1200] [--cross-check]
"""
import sys, os, json, time, argparse, itertools, signal
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'skein'))
from sage.all import QQ, ZZ, PolynomialRing, binomial
from ore_algebra import OreAlgebra
import ore_patch
ore_patch.install()                              # before ANY right_factors call: 0.5's q-case search misses factors
import qhsolve as qh
from jdb import JDB
from qholo import load_J, load_recC, JonesSequence
from minimality_status import verdict

OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'out', 'certify_minimal')
GK = 'Garoufalidis-Koutschan, AGT 13 (2013)'


# ----------------------------------------------------------------------------------------------------------------------
# operators and sequences at q = g
# ----------------------------------------------------------------------------------------------------------------------
def coeffs_at(u, g):
    """[a_b(g, x)] for b = 0..r: the q^N-coefficients of u = {(b, j, e): c} at q = g, as polynomials in x."""
    Rx = PolynomialRing(QQ, 'x'); x = Rx.gen()
    order = max(b for (b, j, e) in u); emin = min(e for (b, j, e) in u)
    co = [Rx(0)] * (order + 1)
    for (b, j, e), c in u.items(): co[b] += c * g ** (e - emin) * x ** j
    return co


def operator_at(u, g):
    """Ahat specialised at q = g, as an ore_algebra q-recurrence operator in x = q^N (coefficients over Q)."""
    ore_patch.check_q(g)
    co = coeffs_at(u, g); Rx = co[0].parent(); x = Rx.gen()
    A = OreAlgebra(Rx, ('Q', {x: g * x}, {})); E = A.gen()
    return sum(co[b] * E ** b for b in range(len(co)))


def apply_op(op, s, g):
    cs = [op[i] for i in range(op.order() + 1)]
    return [sum(cs[i](g ** k) * s[k + i] for i in range(len(cs))) for k in range(len(s) - op.order())]


def poly(P):
    """An ore operator with polynomial coefficients (clear denominators on the left: same right factors)."""
    return P.numerator() if hasattr(P, 'numerator') else P


def degop(P):
    P = poly(P)
    return int(max(P[i].degree() for i in range(P.order() + 1)))


def J_at(J, g):
    return [sum(QQ(c) * g ** e for e, c in Jn.items()) for Jn in J]


def habiro_at(Jg, g):
    """C(0..n-1) at q = g, exactly, from J(1..n) at q = g (qholo.habiro_C_at over Q instead of F_p)."""
    C = []
    for k in range(len(Jg)):
        N = k + 1; A = g ** N + g ** (-N); pr = QQ(1); s = QQ(0)
        for kk in range(k):
            s += C[kk] * pr; pr *= A - g ** (kk + 1) - g ** (-(kk + 1))
        C.append((Jg[k] - s) / pr)
    return C


def eps_type(X, g):
    """(delta, sign): the q -> 1 limit of X = a + b E is b(M) (L - sign * M^delta) up to M-factors."""
    r = -(X[0] / X[1])
    num, den = r.numerator(), r.denominator()
    delta = num.degree() - den.degree()
    lc = QQ(num.leading_coefficient() / den.leading_coefficient())
    return int(delta), (1 if lc > 0 else -1)


class Timeout(Exception): pass


def with_timeout(seconds, f, *a):
    def handler(signum, frame): raise Timeout()
    old = signal.signal(signal.SIGALRM, handler); signal.alarm(int(seconds))
    try: return f(*a)
    finally: signal.alarm(0); signal.signal(signal.SIGALRM, old)


# ----------------------------------------------------------------------------------------------------------------------
# q -> 1: the Newton polygon at q = 1 and the admissible orders (GK Lemma 4.2 / Prop. 4.3)
# ----------------------------------------------------------------------------------------------------------------------
def eps_step(u, knot=None, kind='A'):
    t = time.time()
    Pq = PolynomialRing(QQ, 'q'); q = Pq.gen()
    r = max(b for (b, j, e) in u); emin = min(e for (b, j, e) in u); jmin = min(j for (b, j, e) in u)
    pj = {}
    for (b, j, e), c in u.items(): pj[(b, j)] = pj.get((b, j), 0) + QQ(c) * q ** (e - emin)
    pj = {bj: p for bj, p in pj.items() if p != 0}

    def v1(p):
        v = 0
        while p(1) == 0: p = p // (q - 1); v += 1
        return v
    vj = {bj: v1(p) for bj, p in pj.items()}
    vals = [min([vj[(b, j)] for (bb, j) in pj if bb == b], default=None) for b in range(r + 1)]
    vmin = min(v for v in vals if v is not None)
    horizontal = vals[0] == vmin and vals[r] == vmin          # after dividing out (q-1)^vmin: v(a_0) = v(a_r) = 0
    R2 = PolynomialRing(QQ, 'M,L'); M, L = R2.gens()
    E = sum((p // (q - 1) ** vmin)(1) * M ** (j - jmin) * L ** b for (b, j), p in pj.items())
    F = E.factor()
    Lf = [(int(f.degree(L)), int(f.degree(M)), int(m), f) for f, m in F if f.degree(L) > 0]
    sums = {0}
    for dL, dM, m, f in Lf: sums = {s + i * dL for s in sums for i in range(m + 1)}
    admissible = sorted(s for s in sums if s < r) if horizontal else list(range(r))
    rec = {'hypothesis': "%s Prop. 4.3: after dividing out the content (q-1)^vmin, v_(q-1)(a_b) >= 0 for all b and "
                         "v(a_0) = v(a_r) = 0 (Newton polygon at q = 1 horizontal)" % GK,
           'valuations': vals, 'vmin': int(vmin), 'horizontal': bool(horizontal),
           'eps_L_factors': [{'L_degree': dL, 'M_degree': dM, 'multiplicity': m, 'factor': str(f) if len(str(f)) < 120 else None}
                             for dL, dM, m, f in Lf],
           'eps_M_content_degree': int(sum(f.degree(M) * m for f, m in F if f.degree(L) == 0)),
           'admissible_orders': [int(s) for s in admissible],
           'note': 'orders m < r a right factor (hence A_min) can have: subset sums of the L-degrees above'
                   if horizontal else 'hypothesis fails: every order 0..r-1 stays admissible'}
    if kind == 'A' and knot:                                  # aj/check_aj.py's orientation of eps(Ahat) against A_K
        try:
            import check_aj
            holds, ori, cof = check_aj.check(knot, u)
            rec['aj'] = check_aj.describe(knot, ori, cof)[0] if holds else 'A_K does not divide eps(Ahat) in any orientation'
        except Exception as ex: rec['aj'] = 'not checked (%s)' % type(ex).__name__
    rec['seconds'] = time.time() - t
    return rec


# ----------------------------------------------------------------------------------------------------------------------
# the searches at q = g
# ----------------------------------------------------------------------------------------------------------------------
def last_power_root(p, g):
    """The largest k >= 0 with p(g^k) = 0 (exact, g an integer > 1), or None; -1 means p = 0 (no window)."""
    if p == 0: return -1
    g = int(g); last = None
    for rt, _ in p.roots(QQ):
        if rt < 1 or rt.denominator() != 1: continue
        n = int(rt); k = 0
        while n % g == 0: n //= g; k += 1
        if n == 1: last = k if last is None else max(last, k)
    return last


def window_test(L, P, s, g):
    """v = P J_g for a right factor P of L_g: whether v has a nonzero value past the last root index of tc(Q),
    Q = the left quotient L_g = Q P with denominators cleared on the left (Q P = d L_g, so Q v = d (L_g J_g) = 0
    pointwise: a zero tail of v runs backwards to zero at every index past that root)."""
    P = poly(P); Q, rem = L.quo_rem(P)
    v = apply_op(P, s, g)
    rec = {'kills_J': all(x == 0 for x in v), 'windows': len(v)}
    if rem != 0:
        rec.update({'window_start': None, 'nonzero_past_window': False, 'note': 'not a right factor'}); return rec
    last = last_power_root(poly(Q)[0], g)
    if last == -1:
        rec.update({'window_start': None, 'nonzero_past_window': False, 'note': 'tc of the left quotient is 0'}); return rec
    k1 = 0 if last is None else last + 1
    rec.update({'window_start': k1, 'nonzero_past_window': any(x != 0 for x in v[k1:])})
    return rec


def order0_test(L, s, g):
    """No order-0 annihilator: some honest s[k] != 0 at an index past the last k with tc(L_g)(g^k) = 0."""
    last = last_power_root(L[0], g)
    k1 = 0 if last is None else last + 1
    return {'last_tc_root_index': last, 'excluded': last != -1 and any(v != 0 for v in s[k1:])}


def class_guard(F):
    """(total dimension, order of the lclm of every returned operator, largest class) of a right_factors(order=1)
    answer, and whether it is suspect: a class of dimension > 1 or overlapping classes.  Only such answers were hit
    by the first ore_patch's pruning bug, so a suspect answer excludes nothing."""
    fs = [f for grp in F for f in grp]
    rk = 0 if not fs else int((fs[0] if len(fs) == 1 else fs[0].lclm(*fs[1:])).order())
    mx = max([len(grp) for grp in F], default=0)
    return {'total_dim': len(fs), 'rank': rk, 'largest_class': mx, 'suspect': bool(mx > 1 or rk < len(fs))}


def right1_test(L, s, g):
    """Order-1 right factors of L_g (whole classes), each class tested on the honest values."""
    t = time.time(); F = L.right_factors(order=1); groups = []
    for grp in F:
        Lc = grp[0] if len(grp) == 1 else grp[0].lclm(*grp[1:])
        G = {'dim': len(grp), 'exact': all(L % f == 0 for f in grp)}
        G.update(window_test(L, Lc, s, g))
        groups.append(G)
    guard = class_guard(F)
    return {'groups': groups, 'guard': guard,
            'excluded': not guard['suspect'] and all(G['exact'] and G['nonzero_past_window'] for G in groups),
            'none_found': not groups, 'seconds': time.time() - t}


def factor_test(L, s, g):
    """Order-1 LEFT factors X of L_g (right factors of the adjoint); each cofactor R (L_g = X R) tested on the values.
    Returns (record, R of the first one-dimensional class whose R does not kill the values, or None)."""
    t = time.time()
    La = L.adjoint(); F = La.right_factors(order=1)
    out = {'q': str(g), 'left_factors': [], 'seconds': 0.0}; Rkeep = None
    for grp in F:
        if len(grp) != 1:           # a projective family of left factors: testing one member proves nothing
            out['left_factors'].append({'dim': len(grp), 'exact': False, 'R_kills_J': None,
                                        'note': 'class of dimension %d: a family of left factors, not handled' % len(grp)})
            continue
        f = grp[0]
        G, rem = La.quo_rem(f)
        R = G.adjoint(); X, rem2 = L.quo_rem(R)
        w = window_test(L, R, s, g)
        delta, sign = eps_type(X, g)
        lf = {'dim': 1, 'exact': bool(rem == 0 and rem2 == 0 and X.order() == 1 and R.order() == L.order() - 1),
              'R_degree': degop(R), 'R_kills_J': w['kills_J'], 'windows': w['windows'],
              'R_window_start': w['window_start'], 'R_nonzero_past_window': w['nonzero_past_window'],
              'eps_X': 'L %s %s' % ('-' if sign > 0 else '+', '1' if delta == 0 else 'M^%d' % delta)}
        out['left_factors'].append(lf)
        if Rkeep is None and lf['exact'] and lf['R_nonzero_past_window']: Rkeep = poly(R)
    out['seconds'] = time.time() - t
    out['guard'] = class_guard(F)
    out['order_r_minus_1_excluded'] = not out['guard']['suspect'] and \
        all(lf['exact'] and lf.get('R_nonzero_past_window') for lf in out['left_factors'])
    return out, Rkeep


def ext_tests(L, R, orders, right1, cap, seconds):
    """Orders 2..r-2 via exterior powers (GK Thm 4.8): {m: record}."""
    r = L.order()
    T, n, shift, name = (R, r - 1, 1, 'R') if R is not None else (L, r, 0, 'Ahat')
    cache = {}; out = {}
    for m in orders:
        k = m - shift
        kk, dual = (k, False) if k <= n - k else (n - k, True)
        opname = 'ext^%d %s%s' % (kk, name, '*' if dual else '')
        rec = {'k': k, 'operator': opname, 'size': int(binomial(n, kk))}
        if kk == 1 and not dual and right1['none_found']:
            rec.update({'excluded': True, 'note': 'order-1 right factors of %s are right factors of Ahat_g: none' % name})
            out[m] = rec; continue
        if binomial(n, kk) > cap:
            rec.update({'excluded': False, 'note': 'open: binomial(%d, %d) = %d > cap %d' % (n, kk, binomial(n, kk), cap)})
            out[m] = rec; continue
        if opname not in cache:
            t = time.time()
            try:
                def run():
                    P = poly(T.adjoint()) if dual else T
                    W = poly(P.exterior_power(kk)) if kk > 1 else P
                    tb = time.time() - t
                    F = W.right_factors(order=1)
                    return {'order': int(W.order()), 'degree': degop(W), 'build_seconds': tb,
                            'factor_classes': len(F), 'excluded': not F}
                c = with_timeout(seconds, run)
            except Timeout: c = {'excluded': False, 'note': 'open: over %ds' % seconds}
            c['seconds'] = time.time() - t; cache[opname] = c
        rec.update(cache[opname])
        if not rec.get('excluded') and 'note' not in rec: rec['note'] = 'open: %s has an order-1 right factor' % opname
        out[m] = rec
    return out


def rectangle_probe(knot, order, span, primes):
    J, meta = load_J(knot); rec = load_recC(knot) if os.path.exists('out/qholo/%s_recC.json' % knot) else None
    cells = [(b, j) for b in range(order + 1) for j in range(span + 1)]
    nrows = len(cells) + qh.NUSE_EXTRA
    seq = JonesSequence(knot, J, meta, rec, 4, nrows + order + 2)
    if nrows + order + 2 > len(J) and rec is None: return None
    return [qh.probe_dim(seq.at, cells, p, nrows) for p in primes]


# ----------------------------------------------------------------------------------------------------------------------
# per knot
# ----------------------------------------------------------------------------------------------------------------------
def certify(knot, qs, span_factor, probe=True, factor=True, kind='A', use_eps=True, ext=True, cap=21, ext_seconds=1200,
            cross=False):
    u, meta = JDB().op(knot, kind)
    if u is None or not meta.get('valid'): return None
    r = max(b for (b, j, e) in u); d = max(j for (b, j, e) in u) - min(j for (b, j, e) in u)
    J, _ = load_J(knot)
    res = {'knot': knot, 'kind': kind, 'sequence': 'J(N), x = q^(N-1)' if kind == 'A' else 'Habiro C(k), x = q^k',
           'order': r, 'qN_degree': d, 'honest': len(J), 'ore_patch': ore_patch.installed()}
    if use_eps: res['q1'] = eps_step(u, knot, kind)
    adm = res['q1']['admissible_orders'] if use_eps else list(range(r))
    res['admissible_orders'] = adm
    excluded = {m: [] for m in adm}; killers = []; flags = []
    if factor:
        res['factor_tests'] = []; res['q_tests'] = []
        for g in qs:
            g = ore_patch.check_q(QQ(g))
            L = operator_at(u, g)
            s = J_at(J, g)
            if kind == 'C': s = habiro_at(s, g)
            co = coeffs_at(u, g)
            spec = {'lc_nonzero_at_g': bool(co[r] != 0), 'tc_nonzero_at_g': bool(co[0] != 0)}
            sane = all(v == 0 for v in apply_op(L, s, g))
            qt = {'q': str(g), 'specialisation': spec, 'sane': sane}
            ok_g = sane and spec['lc_nonzero_at_g'] and spec['tc_nonzero_at_g']
            if not sane: flags.append('q=%s: the operator does not kill the honest values' % g)
            if 0 in excluded:
                qt['order0'] = order0_test(L, s, g)
                if ok_g and qt['order0']['excluded']: excluded[0].append(str(g))
            if 1 in excluded or any(2 <= m <= r - 2 for m in adm):
                qt['right_order1'] = right1_test(L, s, g)
                if any(G['kills_J'] for G in qt['right_order1']['groups']): killers.append('q=%s: an order-1 right factor kills the values' % g)
                if any(not G['kills_J'] and not G['nonzero_past_window'] for G in qt['right_order1']['groups']):
                    flags.append('q=%s: an order-1 right factor is nonzero on the values only before its window' % g)
                if qt['right_order1']['guard']['suspect']:
                    flags.append('q=%s: right1 returned a class of dimension > 1 or overlapping classes (%s)' % (g, qt['right_order1']['guard']))
                if ok_g and 1 in excluded and qt['right_order1']['excluded']: excluded[1].append(str(g))
            ft, R = factor_test(L, s, g)
            ft['sane'] = sane
            ft['order_r_minus_1_excluded'] = ft['order_r_minus_1_excluded'] and sane
            res['factor_tests'].append(ft)
            if any(lf.get('R_kills_J') for lf in ft['left_factors']): killers.append('q=%s: a cofactor R kills the values' % g)
            if any(lf.get('R_kills_J') is False and not lf.get('R_nonzero_past_window') for lf in ft['left_factors']):
                flags.append('q=%s: a cofactor R is nonzero on the values only before its window' % g)
            if any(lf['dim'] != 1 for lf in ft['left_factors']): flags.append('q=%s: a left-factor class of dimension > 1' % g)
            elif ft['guard']['suspect']: flags.append('q=%s: left1 returned overlapping classes (%s)' % (g, ft['guard']))
            if ok_g and r - 1 in excluded and r - 1 >= 1 and ft['order_r_minus_1_excluded']: excluded[r - 1].append(str(g))
            mids = [m for m in adm if 2 <= m <= r - 2 and (cross or not excluded[m])]
            if ext and mids and ok_g:
                qt['exterior'] = {str(m): v for m, v in ext_tests(L, R, mids, qt['right_order1'], cap, ext_seconds).items()}
                for m in mids:
                    if qt['exterior'][str(m)].get('excluded'): excluded[m].append(str(g))
            res['q_tests'].append(qt)
    if probe and r >= 3 and kind == 'A':         # at r = 2 the only lower order, 1 = r - 1, is the factor test's
        span = max(int(span_factor * d), d + 20)
        res['rectangle'] = {'order': r - 1, 'span': span, 'dims': rectangle_probe(knot, r - 1, span, qh.PRIMES[:2]),
                            'kind': 'evidence: bounded q^N-degree span, not a proof of minimality'}
    res['excluded_orders'] = {str(m): v for m, v in excluded.items()}
    open_orders = [m for m in adm if not excluded[m]]
    res['open_orders'] = open_orders
    res['flags'] = killers + flags
    res.update(verdict(open_orders, killers + flags, factor))
    return res


def summary(res):
    k, r = res['knot'], res['order']
    parts = []
    q1 = res.get('q1')
    if q1:
        parts.append("q=1: %s, eps L-degrees %s -> admissible %s" % (
            'horizontal' if q1['horizontal'] else 'NOT horizontal',
            [f['L_degree'] for f in q1['eps_L_factors'] for _ in range(f['multiplicity'])], q1['admissible_orders']))
    for qt, ft in zip(res.get('q_tests', []), res.get('factor_tests', [])):
        if not qt['sane']: parts.append("q=%s: operator does NOT kill the honest values" % qt['q']); continue
        bits = []
        if 'right_order1' in qt:
            gr = qt['right_order1']['groups']
            why = ('none kills' if qt['right_order1']['excluded'] else 'ONE KILLS' if any(G['kills_J'] for G in gr)
                   else 'nonzero only before a window' if any(not G.get('nonzero_past_window') for G in gr) else 'suspect classes')
            bits.append('right1: %s' % ('none' if not gr else '%d class(es), %s' % (len(gr), why)))
        lfs = ft['left_factors']
        bits.append('left1: %s' % ('none' if not lfs else ', '.join('eps(X)=%s R deg %s%s' % (lf.get('eps_X'), lf.get('R_degree'), ' KILLS' if lf.get('R_kills_J') else ' (nonzero only before its window)' if lf.get('R_kills_J') is False and not lf.get('R_nonzero_past_window') else '') for lf in lfs)))
        for m, e in sorted(qt.get('exterior', {}).items(), key=lambda t: int(t[0])):
            bits.append('m=%s %s: %s' % (m, e['operator'], 'excluded' if e.get('excluded') else e.get('note', 'open')))
        parts.append("q=%s: %s" % (qt['q'], '; '.join(bits)))
    rect = res.get('rectangle')
    if rect: parts.append("evidence: order <= %d, span <= %d: dims %s" % (rect['order'], rect['span'], rect['dims']))
    return "%-5s %s order %2d  %-22s|  %s" % (k, res['kind'], r, res['status'], ';  '.join(parts)), res['status'] != 'CHECK'


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('knots', nargs='*')
    ap.add_argument('--q', default='2,3'); ap.add_argument('--span-factor', type=float, default=2.0)
    ap.add_argument('--kind', default='A', choices=['A', 'C'], help='A: Ahat on J; C: rec_C on the Habiro coefficients')
    ap.add_argument('--no-probe', action='store_true'); ap.add_argument('--no-factor', action='store_true')
    ap.add_argument('--no-eps', action='store_true', help='skip q -> 1: every order 0..r-1 stays admissible')
    ap.add_argument('--no-ext', action='store_true', help='skip the exterior powers (orders 2..r-2 stay open)')
    ap.add_argument('--ext-cap', type=int, default=21); ap.add_argument('--ext-seconds', type=int, default=1200)
    ap.add_argument('--cross-check', action='store_true', help='repeat the exterior powers at every q (one q suffices)')
    a = ap.parse_args()
    qs = [QQ(g) for g in a.q.split(',')]
    for g in qs: ore_patch.check_q(g)
    db = JDB()
    if a.knots: knots = a.knots
    else:                                        # smallest operators first, straight from the operator store
        import sqlite3
        con = sqlite3.connect(os.path.join(os.path.dirname(OUT), 'jonesrec_ops.sqlite'))
        knots = [k for k, in con.execute("SELECT knot FROM ops WHERE kind=? AND valid=1 GROUP BY knot ORDER BY MIN(terms)", (a.kind,))]
    os.makedirs(OUT, exist_ok=True)
    bad = []; conditional = []; opn = []
    for k in knots:
        t = time.time()
        res = certify(k, qs, a.span_factor, not a.no_probe, not a.no_factor, a.kind, not a.no_eps, not a.no_ext,
                      a.ext_cap, a.ext_seconds, a.cross_check)
        if res is None: print("%-5s no window-validated %s" % (k, 'Ahat' if a.kind == 'A' else 'rec_C'), flush=True); continue
        res['seconds'] = time.time() - t
        json.dump(res, open(os.path.join(OUT, '%s%s.json' % (k, '' if a.kind == 'A' else '_C')), 'w'), indent=1, default=str)
        line, ok = summary(res)
        print(line + "  (%.0fs)" % res['seconds'], flush=True)
        if not ok: bad.append(k)
        elif res['order_exclusions_complete']: conditional.append(k)
        else: opn.append('%s %s' % (k, res['status'][len('open orders '):] if res['status'].startswith('open') else res['status']))
    print("\nconditional order exclusions complete (all-index annihilation still unproved): %s" % (' '.join(conditional) or '-'))
    print("open: %s" % (', '.join(opn) or '-'))
    if bad: print("CHECK: " + ' '.join(bad))
    sys.exit(1 if bad else 0)
