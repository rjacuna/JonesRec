"""Conditional order-exclusion certificates for a stored Ahat at q = g.

The minimality package tests factor exclusions with complete factor searches.
This script emits, per knot and per q = g, a certificate for every admissible order m < r
(Garoufalidis-Koutschan, AGT 13 (2013); NOTES.md section 11) that a second program can re-check from the certificate
plus the stored operator and J values, with no factor search at all.  The format is aj/MINCERT_FORMAT.md.

All-index annihilation remains an additional hypothesis; neither finite windows nor the store flag prove it.

Setting.  Ahat = sum_b a_b(q, x) Q^b, order r, x = q^N.  Ahat_g is Ahat at q = g over Q(x), E x = g x E, acting on
sequences by (P s)(k) = sum_i p_i(g^k) s(k + i); J_g(k) = J(k + 1) at q = g (x = q^(N-1)).  If Ahat were not minimal,
A_min (order m < r, admissible by the q -> 1 step) specialises to a right factor A_g of Ahat_g of order m that kills
J_g (lc, tc of Ahat nonzero at q = g; minimality/CORRECTNESS.md). Each m is excluded by ONE of:

  common part  Ahat_g as a primitive integer list; lc and tc nonzero; Ahat_g kills the honest J_g values; an order-1
      left factor X and the cofactor R with the exact polynomial identity  L * Ahat_g = (c1 E + c0) R  (X = (c1 E + c0)
      / L, ord R = r - 1); the window of X (1 + the last k with c0(g^k) = 0) and one nonzero value of R J_g past it, so
      R J_g is not eventually zero; eps(Ahat), its factorisation over Q and the admissible orders.
  order 0     a nonzero J_g past the last root g^k of tc(Ahat_g).
  cofactor route (m >= 2, GK Thm 4.8).  If A_g (order m) right-divides Ahat_g and kills J_g, then gcrd(A_g, R) is a
      right factor of R of order m - 1 (R J_g != 0 as a germ, Ahat_g = X R).  So "R has no right factor of order
      k = m - 1" excludes m.  For m = 1 the operator is Ahat_g itself with k = 1 (a found factor must then not kill J_g).
  route dcurv (d-curvature; casmin A, E section 1).  p prime, p !| g, d = ord_p(g), P primitive in Z[x][E],
      lc(P) != 0 mod p.  Phi0(x0) = C0(x0) C0(g x0) ... C0(g^(d-1) x0) over F_p, C0 the Delta-scaled COLUMN companion
      (C0[j+1, j] = lc, C0[i, n-1] = -p_i).  A right factor of order k over Q(x) reduces (Gauss) to one of order k mod
      p, whose quotient module gives a monic degree-k divisor of charpoly(E^d) over F_p(x^d), hence of
      charpoly(Phi0(x0)) over F_p.  k not a subset sum of the irreducible-factor degrees (with multiplicity) excludes k.
      (The row-companion product C(x0) C(g x0) ... is a different operator and unsound; never use it.)
  route squeeze (casmin B, generalised in E section 3).  (i) characteristic 0: any right factor G of order k has
      deg num c_G <= max(e0max, 0) + L + S + (deg p_0 - val p_0), c_G = (-1)^k g_0/g_k, from the Lambda^k system
      c_G sigma(v) = Lambda^k C v, the product formula over q-orbits and G's exponents at 0 / oo being a sub-multiset
      of P's (L: extreme log_g|phi| over degree-k sub-multisets of twisted edge roots; S: root-free Landau bound on the
      large/small roots of p_0 / p_n).  (ii) mod p: a point x0 (Delta(x0) != 0) where charpoly(Phi0(x0)) has exactly
      one monic degree-k divisor h, coprime to its cofactor, makes the order-k right factor of P mod p unique; it is
      given explicitly (monic, coefficients in F_p(x)) and checked by exact right division.  Gauss reduction maps any
      char-0 factor onto it, and deg num of its c_0 is exact; deg > bound excludes k.
  route system (casmin C, Theorem 7, with the TROPICAL bounds of C's tropical.py and crude Cauchy-Binet pole bounds,
      the ones Lean can prove; PLAN P4).  A right factor G of order k gives (c_G, v_G), v_G = Lambda^k M the Pluecker
      vector: c_G sigma(v) = Lambda^k C v.  The local data of P (orbits of the singular points, window unimodularity,
      twisted edge polynomials at 0 and oo factored over Q) give a finite list of classes (S0, growth) with a ratio
      c'' = phi0 q^-mu x^gamma0 prod (pi_a/pi_a(0))^g_O, a denominator D and a degree bound d such that
      c'' D sigma(w) = sigma(D) Lambda^k C w has a nonzero polynomial solution w of degree <= d.  Per class one rank
      witness (p, x0): ord_p g >= d + 2 and the orbit-evaluation matrix M = sum_j e_j s_j Lambda^k T_j nonsingular.
      A class whose M has a 1-dimensional kernel is RESOLVED when an explicit exact solution w* = h v_G of a known
      right factor G is exhibited: the class then holds G only, and G must not kill J_g (Ahat_g route only).
Cheapest first: order 0; dcurv (on R at k = m - 1, then on Ahat_g at k = m); squeeze; system.  An order is marked
excluded only with a certificate; everything else is reported open.

Output: out/mincert/<knot>_g<g>.json and one summary line per knot.  Every certificate is re-derived by self_check()
(the generator's own code, Sage arithmetic instead of numpy where possible) before it is written; the exit status is
nonzero if any fails.  An independent checker (PLAN P2) must not share code with this file.

    sage -python aj/mincert.py KNOT [KNOT ...] [--q 2[,3]] [--routes dcurv,squeeze,system] [--seed 1]
                               [--direct] [--tag SUFFIX]   (cross-checks: another route set / no cofactor route)
"""
import sys, os, json, time, argparse, itertools, random, hashlib, math
HERE = os.path.dirname(os.path.abspath(__file__)); REPO = os.path.dirname(HERE)
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(REPO, 'skein'))
sys.path.insert(0, REPO)
import numpy as np
from sage.all import (QQ, ZZ, GF, PolynomialRing, matrix, identity_matrix, binomial, prod, gcd, lcm, is_prime, Mod,
                      next_prime, prime_range, RealIntervalField, Integer, vector, factor)

OUT = os.path.join(REPO, 'out', 'mincert')
CACHE = os.path.join(OUT, 'cache')
Zx = PolynomialRing(ZZ, 'x'); Qx = PolynomialRing(QQ, 'x'); X = Qx.gen(); Kx = Qx.fraction_field()
RIFp = RealIntervalField(200)
FORMAT = 'mincert/1'
PMAX_NP = 2 ** 29                  # numpy int64 products: n p^2 < 2^63 for n <= 31


def log(*a):
    print(*a, flush=True)


# ----------------------------------------------------------------------------------------------------------------------
# polynomials and operators (coefficient lists low -> high; an operator is [p_0, ..., p_n], p_i in Z[x])
# ----------------------------------------------------------------------------------------------------------------------
def ilist(f):
    return [int(c) for c in Zx(f).list()]


def rlist(f):
    return [str(c) for c in Qx(f).list()]


def sig(f, g):
    """f(g x) for f in Q[x] or Q(x)."""
    if f in Qx: return Qx(f)(QQ(g) * X)
    f = Kx(f); return Kx(f.numerator()(QQ(g) * X)) / Kx(f.denominator()(QQ(g) * X))


def primitive(co):
    """Q[x] list -> (primitive Z[x] list, s) with co = s * result."""
    co = [Qx(c) for c in co]
    den = lcm([a.denominator() for c in co for a in c.list()] or [1])
    zi = [Zx([ZZ(a * den) for a in c.list()]) for c in co]
    ct = gcd([a for c in zi for a in c.list()])
    if zi[-1].leading_coefficient() < 0: ct = -ct
    return [c // ct for c in zi], QQ(ct) / den


def seq_apply(co, s, g):
    n = len(co) - 1
    return [sum(Qx(co[i])(QQ(g) ** k) * s[k + i] for i in range(n + 1)) for k in range(len(s) - n)]


def last_power_root(p, g):
    """The largest k >= 0 with p(g^k) = 0 (g an integer > 1), None if there is none; p must be nonzero."""
    g = int(g); last = None
    for rt, _ in Qx(p).roots(QQ):
        if rt < 1 or rt.denominator() != 1: continue
        m = int(rt); k = 0
        while m % g == 0: m //= g; k += 1
        if m == 1: last = k if last is None else max(last, k)
    return last


def sha(vals):
    return hashlib.sha256('\n'.join(str(v) for v in vals).encode()).hexdigest()


def content(co):
    return int(gcd([a for c in co for a in Zx(c).list()]))


# ----------------------------------------------------------------------------------------------------------------------
# the common part
# ----------------------------------------------------------------------------------------------------------------------
def ahat_at(u, g):
    """Ahat_g from the stored u = {(b, j, e): c}: a_b = sum c g^(e - emin) x^j, returned primitive in Z[x] with the scale."""
    g = QQ(g); r = max(b for (b, j, e) in u); emin = min(e for (b, j, e) in u)
    acc = {}
    for (b, j, e), c in u.items():
        acc[(b, j)] = acc.get((b, j), 0) + QQ(c) * g ** (e - emin)
    co = [Qx(0)] * (r + 1)
    per = {}
    for (b, j), v in acc.items(): per.setdefault(b, {})[j] = v
    for b, dct in per.items(): co[b] = Qx(dct)
    return primitive(co)


def J_at(J, g):
    return [sum(QQ(c) * QQ(g) ** e for e, c in Jn.items()) for Jn in J]


def eps_data(u, r):
    """q -> 1 (GK Lemma 4.2 / Prop. 4.3), retaining the polynomial and its factors."""
    Pq = PolynomialRing(QQ, 'q'); q = Pq.gen()
    emin = min(e for (b, j, e) in u); jmin = min(j for (b, j, e) in u)
    acc = {}
    for (b, j, e), c in u.items(): acc.setdefault((b, j), {})[e - emin] = acc.get((b, j), {}).get(e - emin, 0) + QQ(c)
    pj = {bj: Pq(dct) for bj, dct in acc.items()}
    pj = {bj: p for bj, p in pj.items() if p != 0}

    def v1(p):
        v = 0
        while p(1) == 0: p = p // (q - 1); v += 1
        return v
    vj = {bj: v1(p) for bj, p in pj.items()}
    vals = [min([vj[(b, j)] for (bb, j) in pj if bb == b], default=None) for b in range(r + 1)]
    vmin = min(v for v in vals if v is not None)
    horizontal = vals[0] == vmin and vals[r] == vmin
    R2 = PolynomialRing(QQ, 'M,L'); M, L = R2.gens()
    E = sum((p // (q - 1) ** vmin)(1) * M ** (j - jmin) * L ** b for (b, j), p in pj.items())
    F = E.factor()
    terms = lambda f: sorted([[int(e[0]), int(e[1]), str(c)] for e, c in f.dict().items()])
    Lf = [(int(f.degree(L)), int(m), f) for f, m in F if f.degree(L) > 0]
    sums = {0}
    for dL, m, f in Lf: sums = {s + i * dL for s in sums for i in range(m + 1)}
    adm = sorted(s for s in sums if s < r) if horizontal else list(range(r))
    return {'vmin': int(vmin), 'valuations_per_b': vals, 'horizontal': bool(horizontal), 'jmin': int(jmin),
            'eps_terms_M_L_c': terms(E), 'unit': str(F.unit()),
            'factors': [{'terms_M_L_c': terms(f), 'multiplicity': int(m), 'L_degree': int(f.degree(L)),
                         'M_degree': int(f.degree(M))} for f, m in F],
            'L_degrees_with_multiplicity': sorted(dL for dL, m, f in Lf for _ in range(m)),
            'admissible_orders': [int(s) for s in adm]}


def get_R(knot, g, u, A, s):
    """Find a cofactor using current numeric arithmetic; witnesses are checked again by common_part."""
    os.makedirs(CACHE, exist_ok=True)
    fn = os.path.join(CACHE, 'R_%s_g%s.json' % (knot, g))
    if os.path.exists(fn):
        d = json.load(open(fn))
        return [Zx(c) for c in d['R']], 'cache (%s)' % d['source']
    from minimality.numeric import Arithmetic, B, K, ore_patch
    from ore_algebra import OreAlgebra
    g = ore_patch.check_q(g); ore_patch.install(); t = time.time()
    arithmetic = Arithmetic(g)
    coefficients = [K(B(Qx(a).list())) for a in A]
    dual = arithmetic.adjoint(coefficients)
    denominator = lcm([a.denominator() for a in dual])
    algebra = OreAlgebra(B, ('E', {B.gen(): g * B.gen()}, {}))
    operator = algebra([B(a * denominator) for a in dual])
    # Discovery needs only one checked witness, not completeness of this search.
    for family in operator.right_factors(order=1):
        for factor in family:
            if operator.quo_rem(factor)[1]:
                raise ValueError('cofactor search returned a nonfactor')
            co = arithmetic.cofactor(coefficients, -K(factor[0]) / K(factor[1]))
            D = lcm([c.denominator() for c in co])
            R, _ = primitive([Qx(B(c * D).list()) for c in co])
            relation = left_factor(A, R, g)
            if relation is None:
                raise ValueError('cofactor product identity failed')
            c0, _, _ = relation
            last = last_power_root(c0, g)
            start = 0 if last is None else last + 1
            if not any(v != 0 for v in seq_apply(R, s, g)[start:]):
                continue
            src = 'minimality.numeric cofactor discovery at q=%s, %.0fs' % (g, time.time() - t)
            with open(fn, 'w') as handle:
                json.dump({'knot': knot, 'g': int(g), 'source': src, 'R': [ilist(c) for c in R]}, handle)
            return R, src
    return None, 'no usable order-1 left-factor witness found'


def left_factor(A, R, g):
    """(c0, c1, L) with L * a_i = c1 * sigma(r_(i-1)) + c0 * r_i for all i (polynomials), or None."""
    r = len(A) - 1; n = len(R) - 1
    if n != r - 1: return None
    x1 = Kx(A[r]) / Kx(sig(R[n], g)); x0 = Kx(A[0]) / Kx(R[0])
    L = lcm(x1.denominator(), x0.denominator())
    c1 = Qx(x1 * L); c0 = Qx(x0 * L)
    (c0, c1, L), _ = primitive([c0, c1, L])
    for i in range(r + 1):
        lhs = L * Qx(A[i])
        rhs = (c1 * sig(R[i - 1], g) if i >= 1 else 0) + (c0 * Qx(R[i]) if i <= n else 0)
        if lhs != rhs: return None
    return c0, c1, L


def common_part(knot, g, u, meta, J, want_R=True):
    t0 = time.time()
    A, scale = ahat_at(u, g); r = len(A) - 1
    s = J_at(J, g)
    kills = all(v == 0 for v in seq_apply(A, s, g))
    com = {'g': int(g), 'order': r, 'Ahat_store': {'id': meta.get('id'), 'terms': len(u), 'source': meta.get('source')},
           'Ahat_g': [ilist(c) for c in A], 'Ahat_g_scale': str(scale),
           'lc_nonzero': bool(A[r] != 0), 'tc_nonzero': bool(A[0] != 0),
           'J': {'honest': len(J), 'indexing': 'J_g[k] = J(k+1) at q = g, x = g^k', 'sha256_J_g': sha(s)},
           'Ahat_g_kills_J_g': bool(kills), 'windows_checked': len(s) - r}
    last = last_power_root(A[0], g); k1 = 0 if last is None else last + 1
    nz = next((i for i in range(k1, len(s)) if s[i] != 0), None)
    com['order0'] = {'last_tc_power_root': last, 'window_start': k1, 'nonzero_index': nz,
                     'excluded': nz is not None}
    R = None
    if want_R and r >= 2:
        R, src = get_R(knot, g, u, A, s)
        if R is not None:
            lf = left_factor(A, R, g)
            if lf is None: com['cofactor'] = {'ok': False, 'note': 'Ahat_g = X R fails (%s)' % src}; R = None
            else:
                c0, c1, L = lf
                v = seq_apply(R, s, g)
                xv = [c1(QQ(g) ** k) * v[k + 1] + c0(QQ(g) ** k) * v[k] for k in range(len(v) - 1)]
                lastX = last_power_root(c0, g); w1 = 0 if lastX is None else lastX + 1
                i = next((i for i in range(w1, len(v)) if v[i] != 0), None)
                com['cofactor'] = {'ok': i is not None and all(z == 0 for z in xv), 'R_source': src,
                                   'R': [ilist(c) for c in R], 'R_order': len(R) - 1,
                                   'R_degree': int(max(c.degree() for c in R)),
                                   'X': {'c0': ilist(c0), 'c1': ilist(c1), 'L': ilist(L)},
                                   'identity': 'L * a_i = c1(x) * r_(i-1)(g x) + c0(x) * r_i(x), i = 0..r',
                                   'X_kills_RJ_on_honest_range': bool(all(z == 0 for z in xv)),
                                   'window_start': w1, 'last_c0_power_root': lastX,
                                   'RJ_nonzero_index': i, 'RJ_value': str(v[i]) if i is not None else None}
                if not com['cofactor']['ok']: R = None
        else: com['cofactor'] = {'ok': False, 'note': src}
    com['seconds'] = time.time() - t0
    return com, A, R, s


# ----------------------------------------------------------------------------------------------------------------------
# mod p: the Delta-scaled column-companion product Phi0 (numpy batches) and its charpoly
# ----------------------------------------------------------------------------------------------------------------------
def modp_lists(P, p):
    return [[int(a) % p for a in Zx(c).list()] for c in P]


def horner(cl, z, p):
    v = np.zeros_like(z)
    for a in reversed(cl): v = (v * z + a) % p
    return v


def phi0_batch(Pp, g, p, d, x0s):
    """Phi0(x0) = C0(x0) C0(g x0) ... C0(g^(d-1) x0) mod p for an array of x0 (shape (T, n, n)), and Delta(x0) != 0."""
    n = len(Pp) - 1; T = len(x0s)
    Phi = np.broadcast_to(np.eye(n, dtype=np.int64), (T, n, n)).copy()
    z = np.array([int(a) % p for a in x0s], dtype=np.int64); good = np.ones(T, dtype=bool)
    for _ in range(d):
        vals = [horner(Pp[j], z, p) for j in range(n + 1)]
        lc = vals[n]; good &= (lc != 0)
        new = np.empty_like(Phi)
        new[:, :, :n - 1] = (Phi[:, :, 1:] * lc[:, None, None]) % p
        last = np.zeros((T, n), dtype=np.int64)
        for j in range(n): last = (last + Phi[:, :, j] * vals[j][:, None]) % p
        new[:, :, n - 1] = (-last) % p
        Phi = new; z = (z * (g % p)) % p
    return Phi, good


def phi0_sage(P, g, p, d, x0):
    """The same product with Sage matrices (used by self_check)."""
    F = GF(p); Pp = [Zx(c).change_ring(F) for c in P]; n = len(P) - 1
    Phi = identity_matrix(F, n); z = F(x0)
    for _ in range(d):
        C = matrix(F, n, n); lc = Pp[n](z)
        for j in range(n - 1): C[j + 1, j] = lc
        for i in range(n): C[i, n - 1] = -Pp[i](z)
        Phi = Phi * C; z *= F(g)
    return Phi


def pattern(cp):
    fac = list(cp.factor())
    return sorted(int(f.degree()) for f, e in fac for _ in range(e)), fac


def subset_sums(pat):
    s = {0}
    for a in pat: s |= {b + a for b in s}
    return s


def degree_k_divisors(fac, k):
    """exponent tuples t (0 <= t_i <= e_i) with sum t_i deg f_i = k."""
    out = []
    def rec(i, left, cur):
        if i == len(fac):
            if left == 0: out.append(tuple(cur))
            return
        f, e = fac[i]; dg = int(f.degree())
        for t in range(min(e, left // dg) + 1): rec(i + 1, left - t * dg, cur + [t])
    rec(0, k, [])
    return out


def rigid_divisor(fac, k):
    """The unique monic degree-k divisor h of the charpoly, if there is exactly one and it is coprime to its cofactor."""
    ds = degree_k_divisors(fac, k)
    if len(ds) != 1: return None
    t = ds[0]
    if any(ti not in (0, e) for ti, (f, e) in zip(t, fac)): return None
    return t


def order_of(g, p):
    return int(Mod(g, p).multiplicative_order())


def hypotheses_modp(P, g, p):
    F = GF(p)
    return {'p_prime': bool(is_prime(p)), 'p_ndiv_g': bool(int(g) % p != 0), 'd': order_of(g, p),
            'content': content(P), 'p_ndiv_content': bool(content(P) % p != 0),
            'lc_nonzero_mod_p': bool(Zx(P[-1]).change_ring(F) != 0)}


# ----------------------------------------------------------------------------------------------------------------------
# route dcurv
# ----------------------------------------------------------------------------------------------------------------------
def dcurv_scan(P, g, ks, rng, max_points=240, dmax=160, per_prime=4, pstart=50):
    """{k: certificate} for the k in ks excluded at some (p, x0)."""
    n = len(P) - 1; found = {}; tried = 0; t = time.time()
    ks = [k for k in ks if 1 <= k <= n - 1]
    for p in prime_range(pstart, 10 ** 6):
        if len(found) == len(ks) or tried >= max_points: break
        if int(g) % p == 0 or content(P) % p == 0: continue
        d = order_of(g, p)
        if d < 2 or d > dmax: continue
        F = GF(p)
        if Zx(P[n]).change_ring(F) == 0: continue
        x0s = [rng.randrange(1, p) for _ in range(per_prime)]
        Phi, _ = phi0_batch(modp_lists(P, p), g, p, d, x0s); tried += len(x0s)
        Pt = PolynomialRing(F, 't')
        for i, x0 in enumerate(x0s):
            cp = matrix(F, Phi[i].tolist()).charpoly('t'); pat, _ = pattern(cp); sums = subset_sums(pat)
            for k in ks:
                if k not in found and k not in sums:
                    found[k] = {'route': 'dcurv', 'p': int(p), 'd': int(d), 'x0': int(x0),
                                'charpoly_low_to_high': [int(c) for c in cp.list()],
                                'factor_degrees': pat, 'subset_sums': sorted(int(a) for a in sums), 'k': int(k),
                                'hypotheses': hypotheses_modp(P, g, p)}
    return found, {'points': tried, 'seconds': time.time() - t}


# ----------------------------------------------------------------------------------------------------------------------
# edge data at 0 and oo (twisted edge polynomials factored over Q; C's hypsys, patch convention y(qx)/y(x) ~ phi x^gamma)
# ----------------------------------------------------------------------------------------------------------------------
def _hull(points, lower=True):
    pts = sorted(points); sgn = 1 if lower else -1; H = []
    for pt in pts:
        while len(H) >= 2:
            (b1, v1), (b2, v2) = H[-2], H[-1]
            cr = (v2 - v1) * (pt[0] - b1) - (pt[1] - v1) * (b2 - b1)
            if sgn * cr >= 0: H.pop()
            else: break
        H.append(pt)
    edges = []
    for (b1, v1), (b2, v2) in zip(H, H[1:]):
        sl = QQ(v2 - v1) / QQ(b2 - b1)
        on = [b for (b, v) in pts if b1 <= b <= b2 and (v - v1) * (b2 - b1) == (v2 - v1) * (b - b1)]
        edges.append((-sl, on))
    return edges


def edge_roots(P, g, at_inf):
    """[(gamma, f, mult)]: the twisted edge polynomial of each edge, chi = sum_b lead(p_b) g^(gamma C(b,2)) T^(b - b0),
    factored over Q into monic irreducibles f (lower hull of (b, ord_0 p_b) at 0, upper hull of (b, deg p_b) at oo)."""
    T = PolynomialRing(QQ, 'T').gen(); co = [Qx(c) for c in P]
    if at_inf:
        pts = [(b, c.degree()) for b, c in enumerate(co) if c != 0]; lead = {b: c.leading_coefficient() for b, c in enumerate(co) if c != 0}
    else:
        pts = [(b, c.valuation()) for b, c in enumerate(co) if c != 0]; lead = {b: c[c.valuation()] for b, c in enumerate(co) if c != 0}
    out = []
    for gamma, bs in _hull(pts, lower=not at_inf):
        if gamma not in ZZ: raise NotImplementedError('non-integer slope %s' % gamma)
        b0 = min(bs)
        chi = sum(lead[b] * QQ(g) ** (gamma * binomial(b, 2)) * T ** (b - b0) for b in bs)
        for f, m in chi.factor():
            if f.degree() == 0: continue
            out.append((ZZ(gamma), f.monic(), int(m)))
    return out


def submultisets(roots, k):
    def rec(i, left):
        if i == len(roots):
            if left == 0: yield ()
            return
        dg = roots[i][1].degree()
        for t in range(min(left // dg, roots[i][2]) + 1):
            for rest in rec(i + 1, left - t * dg): yield (t,) + rest
    return list(rec(0, k))


def S_phi(roots, mults, g, at_inf):
    """(gamma_sum, phi, slopes): phi = prod of the chosen roots * q^tau, tau = sum_b b gamma_(b) with the slopes decreasing
    at 0 and increasing at oo (C's Theorem 5 (c), (d))."""
    gam = []; ph = QQ(1)
    for (gm, f, _), t in zip(roots, mults):
        gam += [int(gm)] * (t * f.degree()); ph *= ((-1) ** f.degree() * f[0]) ** t
    srt = sorted(gam) if at_inf else sorted(gam, reverse=True)
    tau = sum(i * v for i, v in enumerate(srt))
    return int(sum(gam)), ph * QQ(g) ** tau, tuple(sorted(gam))


def roots_json(roots):
    return [{'gamma': int(gm), 'factor': rlist(f), 'mult': int(m)} for gm, f, m in roots]


# ----------------------------------------------------------------------------------------------------------------------
# route squeeze: (i) the characteristic-0 bound, (ii) the unique mod-p factor
# ----------------------------------------------------------------------------------------------------------------------
def logg_upper(v, g):
    return (RIFp(abs(QQ(v))).log() / RIFp(g).log())


def landau_excess(f, g):
    """upper bound (interval) for sum over the roots rho of f of max(0, log_g |rho|):  log_g ||f||_2 - log_g |lc f|."""
    nrm = sum(RIFp(a) ** 2 for a in f.list()).sqrt()
    return (nrm.log() - RIFp(abs(f.leading_coefficient())).log()) / RIFp(g).log()


def char0_bound(P, g, k):
    """B/E's bound on deg num c_G for any right factor G of order k of P (Lambda^k q-Fuchs + product formula)."""
    n = len(P) - 1
    r0 = edge_roots(P, g, False); ri = edge_roots(P, g, True)
    S0 = [(m,) + S_phi(r0, m, g, False) for m in submultisets(r0, k)]
    Si = [(m,) + S_phi(ri, m, g, True) for m in submultisets(ri, k)]
    if not S0 or not Si: return None
    lo0 = min(logg_upper(ph, g).lower() for m, gs, ph, sl in S0)
    hii = max(logg_upper(ph, g).upper() for m, gs, ph, sl in Si)
    L = RIFp(hii) - RIFp(lo0)
    e0max = max(gs for m, gs, ph, sl in S0); e0min = min(gs for m, gs, ph, sl in S0)
    pn = Qx(P[n]); p0 = Qx(P[0])
    pn1 = pn.shift(-pn.valuation()); p01 = p0.shift(-p0.valuation())
    S_lc = landau_excess(pn1.reverse(), g); S_tc = landau_excess(p01, g)
    dtc = int(p0.degree() - p0.valuation())
    bound = RIFp(max(e0max, 0)) + L + S_lc + S_tc + dtc
    # the same bound in exact arithmetic: deg > max(e0max, 0) + dtc + log_g Phi  <=>  g^(2 (deg - max(e0max,0) - dtc)) > Phi^2
    ph0 = min(abs(ph) for m, gs, ph, sl in S0); phi = max(abs(ph) for m, gs, ph, sl in Si)
    rv = pn1.reverse()
    exact = {'phi0_abs_min': str(ph0), 'phioo_abs_max': str(phi),
             'norm2_sq_rev_pn': str(sum(QQ(a) ** 2 for a in rv.list())), 'rev_pn_lead': str(rv.leading_coefficient()),
             'norm2_sq_p0': str(sum(QQ(a) ** 2 for a in p01.list())), 'p0_lead': str(p01.leading_coefficient()),
             'Phi_sq': str((phi / ph0) ** 2 * sum(QQ(a) ** 2 for a in rv.list()) / rv.leading_coefficient() ** 2
                           * sum(QQ(a) ** 2 for a in p01.list()) / p01.leading_coefficient() ** 2)}
    return {'k': int(k), 'log_base': int(g), 'roots0': roots_json(r0), 'rootsoo': roots_json(ri), 'exact': exact,
            'e0_range': [int(e0min), int(e0max)], 'L_upper': float(L.upper()),
            'S_lc_upper': float(S_lc.upper()), 'S_tc_upper': float(S_tc.upper()),
            'deg_p0_minus_val_p0': dtc, 'bound_deg_num_cG': float(bound.upper()),
            'bound_formula': 'max(e0max,0) + L + S_lc + S_tc + (deg p_0 - val p_0)'}


def primes_with_order(g, dlo, dhi, P, pmax=PMAX_NP, need=1, avoid=(), pmin=10 ** 5):
    """primes pmin <= p < pmax with d = ord_p(g) in [dlo, dhi], p !| content(P), lc(P) != 0 mod p (smallest d first;
    pmin keeps enough distinct points x0)."""
    out = []
    ct = content(P)
    for d in range(dlo, dhi + 1):
        fs = [int(l) for l, _ in ZZ(d).factor()]
        t = 1
        while 1 + d * t < pmax:
            p = 1 + d * t; t += 1
            if p < pmin or p in avoid or pow(int(g), d, p) != 1: continue
            if not is_prime(p) or any(pow(int(g), d // l, p) == 1 for l in fs): continue
            if ct % p == 0 or Zx(P[-1]).change_ring(GF(p)) == 0: continue
            out.append((p, d)); break
        if len(out) >= need: break
    return out


def rem_right_modp(Pp, cs, g, p):
    """remainder of P mod p on division on the right by the monic E^k + sum c_i E^i (c_i in F_p(x)); zero iff it divides."""
    F = GF(p); Px = PolynomialRing(F, 'x'); xx = Px.gen(); K = Px.fraction_field()
    s = lambda h: K(h.numerator()(F(g) * xx)) / K(h.denominator()(F(g) * xx))
    k = len(cs); cur = [K(1)] + [K(0)] * (k - 1); rem = [K(0)] * k
    for pj in Pp:
        rem = [rem[i] + K(pj) * cur[i] for i in range(k)]
        top = s(cur[k - 1]); sh = [K(0)] + [s(cur[i]) for i in range(k - 1)]
        cur = [sh[i] - top * cs[i] for i in range(k)]
    return rem


def squeeze_try(P, g, k, bound, p, d, rng, max_pts):
    """At (p, d): sample x0, keep the rigid points (exactly one monic degree-k divisor h of charpoly(Phi0(x0)), coprime to
    its cofactor), read the order-k factor's coefficients off ker h(Phi0(x0)^T) (the initial vectors of the factor's
    solutions: Phi0^T is the Delta-scaled sequence monodromy), reconstruct them in F_p(x) and verify by exact right
    division.  Returns (mod-p record or None, info)."""
    F = GF(p); n = len(P) - 1; Pp = modp_lists(P, p); Pt = PolynomialRing(F, 't'); Px = PolynomialRing(F, 'x')
    K = Px.fraction_field()
    pairs = []; rigid_pt = None; seen = set(); T = 0; t0 = time.time(); need = 2 * int(bound) + 100
    while True:
        while len(pairs) < need and T < max_pts:
            batch = []
            while len(batch) < 1500 and len(seen) < p - 2:
                x0 = rng.randrange(1, p)
                if x0 not in seen: seen.add(x0); batch.append(x0)
            if not batch: break
            Phi, good = phi0_batch(Pp, g, p, d, batch); T += len(batch)
            for i, x0 in enumerate(batch):
                if not good[i]: continue
                Mx = matrix(F, Phi[i].tolist()); cp = Mx.charpoly('t'); fac = list(cp.factor())
                tt = rigid_divisor(fac, k)
                if tt is None: continue
                h = prod(f ** e for (f, e), ti in zip(fac, tt) if ti)
                B = Pt(h)(Mx.transpose()).right_kernel_matrix().transpose()
                if B.ncols() != k or B[:k, :].det() == 0: continue
                G = B * B[:k, :].inverse()
                pairs.append((F(x0), [-G[k, i] for i in range(k)]))
                if rigid_pt is None:
                    rigid_pt = {'x0': int(x0), 'charpoly_low_to_high': [int(c) for c in cp.list()],
                                'factors': [{'poly_low_to_high': [int(a) for a in f.list()], 'mult': int(e)} for f, e in fac],
                                'divisor_exponents': [int(a) for a in tt]}
            if rigid_pt is None and T >= 3000:
                return None, {'note': 'no rigid point for k=%d among %d points at p=%d' % (k, T, p),
                              'seconds': time.time() - t0}
        cs = reconstruct(pairs, F, Px, K) if len(pairs) >= 40 else None
        if cs is not None and all(r_ == 0 for r_ in rem_right_modp(Pp, cs, g, p)):
            c0 = cs[0]
            return {'p': int(p), 'd': int(d), 'rigid_point': rigid_pt,
                    'factor_c': [{'num': [int(a) for a in c.numerator().list()],
                                  'den': [int(a) for a in c.denominator().list()]} for c in cs],
                    'deg_num_c0': int(c0.numerator().degree()), 'deg_den_c0': int(c0.denominator().degree()),
                    'exact_right_division': True, 'hypotheses': hypotheses_modp(P, g, p)}, \
                   {'points': T, 'rigid_points': len(pairs), 'seconds': time.time() - t0}
        if T >= max_pts or len(seen) >= p - 2:
            return None, {'note': 'reconstruction failed within %d points (p=%d, d=%d, %d rigid)' % (T, p, d, len(pairs)),
                          'seconds': time.time() - t0}
        need = int(len(pairs) * 1.6) + 50


def reconstruct(pairs, F, Px, K, holdout=30):
    """Rational reconstruction of each coefficient from (x0, values) pairs; None unless the holdout agrees."""
    N = len(pairs); ntr = N - holdout
    if ntr < 8: return None
    xs = [a for a, _ in pairs]; k = len(pairs[0][1]); out = []
    mod = prod(Px.gen() - a for a in xs[:ntr]); h = (ntr - 1) // 2
    for i in range(k):
        Pint = Px.lagrange_polynomial([(a, v[i]) for a, v in pairs[:ntr]])
        try: num, den = Pint.rational_reconstruction(mod, h, ntr - 1 - h)
        except (ValueError, ArithmeticError): return None
        if den == 0: return None
        fr = K(num) / K(den)
        if not all(fr.denominator()(a) != 0 and fr(a) == v[i] for a, v in pairs[ntr:]): return None
        out.append(fr)
    return out


def squeeze_route(P, g, k, rng, dcap=640, max_pts=60000):
    """The squeeze for (P, k): bound, then mod-p factors at increasing d until deg num c_0 > bound."""
    t0 = time.time()
    try: bd = char0_bound(P, g, k)
    except NotImplementedError as ex: return None, {'note': 'squeeze: %s' % ex}
    if bd is None: return None, {'note': 'squeeze: no degree-k sub-multiset of exponents (no factor possible?)'}
    bound = bd['bound_deg_num_cG']
    # quick rigidity probe at a small d
    probe = primes_with_order(g, 20, 60, P, pmax=10 ** 7, pmin=10 ** 4)
    if probe:
        p, d = probe[0]; F = GF(p)
        xs = [rng.randrange(1, p) for _ in range(300)]
        Phi, good = phi0_batch(modp_lists(P, p), g, p, d, xs)
        ok = any(good[i] and rigid_divisor(list(matrix(F, Phi[i].tolist()).charpoly('t').factor()), k) is not None
                 for i in range(len(xs)))
        if not ok: return None, {'note': 'squeeze: no rigid pattern for k=%d in 300 points at (p, d) = (%d, %d)' % (k, p, d),
                                 'bound': bd, 'seconds': time.time() - t0}
    tries = []; dt = max(40, int(bound / 3.5)); used = set()
    while dt <= dcap:
        cand = primes_with_order(g, dt, dt + 80, P, avoid=used)
        if not cand: dt += 80; continue
        p, d = cand[0]; used.add(p)
        mp, info = squeeze_try(P, g, k, bound, p, d, rng, max_pts)
        tries.append(info)
        log('      squeeze k=%d: p=%d d=%d -> %s (%.0fs)' % (k, p, d, 'deg num c0 = %d vs bound %.1f' % (mp['deg_num_c0'], bound)
                                                          if mp else info.get('note'), info.get('seconds', 0)))
        if mp is None:
            if 'no rigid point' in info.get('note', ''): break
            dt = d + 40; continue
        if mp['deg_num_c0'] > bound:
            cert = {'route': 'squeeze', 'k': int(k), 'char0': bd, 'modp': mp,
                    'verdict': 'deg num c0 mod p = %d > %.3f' % (mp['deg_num_c0'], bound)}
            return cert, {'tries': tries, 'seconds': time.time() - t0}
        dnext = d + int(bound - mp['deg_num_c0']) + 20
        dt = max(dnext, d + 10)
    return None, {'note': 'squeeze: no certificate up to d = %d' % dcap, 'tries': tries, 'bound': bound,
                  'seconds': time.time() - t0}


# ----------------------------------------------------------------------------------------------------------------------
# route system (casmin C, Theorem 7): local data, tropical bounds, candidate classes, orbit-evaluation rank witnesses
# ----------------------------------------------------------------------------------------------------------------------
def canon(f, g):
    """f monic irreducible over Q, f(0) != 0 -> (can, s): the roots of f are beta g^s for the roots beta of can, which is
    normalised by 1 <= |can(0)| < g^deg."""
    f = Qx(f).monic(); dg = f.degree(); c0 = abs(f[0]); s = 0; G = QQ(g) ** dg
    while c0 >= G: c0 /= G; s += 1
    while c0 < 1: c0 *= G; s -= 1
    return (f(QQ(g) ** s * X) / QQ(g) ** (s * dg)).monic(), s


def point_poly(can, j, g):
    """monic Q-polynomial whose roots are beta g^j (beta the roots of can)."""
    return Qx(can(X / QQ(g) ** j)).monic()


def ordpi(f, pi):
    if f == 0: return 10 ** 9
    v = 0
    while True:
        qq, rr = f.quo_rem(pi)
        if rr != 0: return v
        f = qq; v += 1


def window_unimodular(P, g, can, o):
    """T_O = C(g^(w-1) x) ... C(x) = N(x) / den(x) (den = prod p_n(g^i x), N polynomial) is in GL_n of the local ring at
    the roots of pi_a iff ord_pi N_ij >= ord_pi den for all i, j and sum over the window (ord p_0 - ord p_n) = 0.
    Computed exactly in Q[x] / (pi_a^s)."""
    n = len(P) - 1; a, b = o['a'], o['b']; w = b - a + 1
    pia = point_poly(can, a, g)
    vden = sum(ordpi(Qx(P[n])(QQ(g) ** i * X), pia) for i in range(w))
    vdet = sum(v[0] - v[1] for v in o['pts'].values())
    if vdet != 0: return False
    mod = pia ** (vden + 1)
    N = matrix.identity(Qx, n)
    for i in range(w):
        sh = [Qx(c)(QQ(g) ** i * X) % mod for c in P]
        Ct = matrix(Qx, n, n)
        for j in range(n - 1): Ct[j, j + 1] = sh[n]
        for j in range(n): Ct[n - 1, j] = -sh[j]
        N = (Ct * N).apply_map(lambda e: e % mod)
    return all(ordpi(N[i, j], pia) >= vden for i in range(n) for j in range(n))


def local_data(P, g):
    """Orbits of the singular points (irreducible factors, not x, of p_0 p_n), window unimodularity, crude Cauchy-Binet
    pole data (d_k(C_j) >= -ord p_n(j), d_k(C_j^-1) >= -ord p_0(j), whatever k), edge roots at 0 and oo."""
    n = len(P) - 1; t = time.time(); orbs = {}
    for idx, col in ((0, 0), (n, 1)):
        for f, m in Qx(P[idx]).factor():
            if f.degree() == 0 or f == X: continue
            can, s = canon(f, g)
            o = orbs.setdefault(can, {'deg': int(can.degree()), 'pts': {}})
            o['pts'].setdefault(s, [0, 0])[col] += int(m)
    out = []
    for can, o in sorted(orbs.items(), key=lambda t_: (t_[0].degree(), str(t_[0]))):
        js = sorted(o['pts']); o['a'], o['b'] = js[0], js[-1]; a, b = o['a'], o['b']
        uni = window_unimodular(P, g, can, o)
        dL = {a: 0}; acc = 0
        for j in range(a, b + 1): acc -= o['pts'].get(j, [0, 0])[1]; dL[j + 1] = acc
        dR = {b + 1: 0}; acc = 0
        for j in range(b, a - 1, -1): acc -= o['pts'].get(j, [0, 0])[0]; dR[j] = acc
        grow = (0, 0) if uni else (dL[b + 1], -dR[a])
        pa = point_poly(can, a, g)
        out.append({'can': can, 'o': o, 'unimodular': bool(uni), 'growth_range': grow, 'dL': dL, 'dR': dR,
                    'pa': pa, 'rho': pa.leading_coefficient() / pa[0]})
    return {'n': n, 'g': int(g), 'orbits': out, 'roots0': edge_roots(P, g, False), 'rootsoo': edge_roots(P, g, True),
            'seconds': time.time() - t}


def local_json(loc):
    return {'orbits': [{'canonical': rlist(ob['can']), 'deg': ob['o']['deg'],
                        'window': [ob['o']['a'], ob['o']['b']],
                        'points_j_ordp0_ordpn': [[int(j), v[0], v[1]] for j, v in sorted(ob['o']['pts'].items())],
                        'unimodular': ob['unimodular'], 'growth_range': list(ob['growth_range'])}
                       for ob in loc['orbits']],
            'roots0': roots_json(loc['roots0']), 'rootsoo': roots_json(loc['rootsoo'])}


def pole_bounds(ob, gO):
    """P_j = max(0, -max(dL_j - g_O, dR_j)) for j in (a, b] (C's Lemma 4 with the crude divisors)."""
    a, b = ob['o']['a'], ob['o']['b']
    return {j: max(0, -max(ob['dL'][j] - gO, ob['dR'][j])) for j in range(a + 1, b + 1)}


_TROP = {}


def trop_bound(gammas, n, at_inf=False):
    """C's tropical.py: an elementary lower bound for ord_0 of the Pluecker vector (at 0) or upper bound for its degree
    (at oo) of a right factor with slope multiset gammas.  Min-plus propagation of the row recursion
    row_(i+1)[l] = sigma(row_i[l-1]) - sigma(row_i[k-1]) g_l/g_k with ord_0(g_l/g_k) >= N(l) - N(k) (N the lower hull
    from the slopes), then the tropical determinant (an assignment problem) of every k-subset of rows."""
    key = (tuple(sorted(gammas)), n, at_inf)
    if key in _TROP: return _TROP[key]
    from scipy.optimize import linear_sum_assignment
    k = len(gammas); srt = sorted(gammas, reverse=not at_inf); N = [0]
    for gm in srt: N.append(N[-1] - gm)
    if at_inf: N = [-v for v in N]
    INF = 10 ** 9
    B = [[0 if l == i else INF for l in range(k)] for i in range(k)]
    for i in range(k, n):
        prev = B[-1]
        B.append([min(prev[l - 1] if l >= 1 else INF, prev[k - 1] + N[l] - N[k]) for l in range(k)])
    Bm = np.array(B, dtype=float); best = INF
    for J in itertools.combinations(range(n), k):
        sub = Bm[list(J), :]; rr, cc = linear_sum_assignment(sub)
        best = min(best, int(sub[rr, cc].sum()))
    res = best if not at_inf else -best
    _TROP[key] = res
    return res


def qlog(g, r):
    r = QQ(r)
    if r <= 0: return None
    t = 0; num, den = r.numerator(), r.denominator()
    while num % g == 0: num //= g; t += 1
    while den % g == 0: den //= g; t -= 1
    return t if num == 1 and den == 1 else None


def enumerate_classes(loc, k):
    """Every (S0, growth) with its compatible S_oo, the tropical mu, delta and the degree bound d (C's Theorem 7):
    (F) gamma_oo = gamma_0 + sum g_O deg pi_O; (Q) phi_oo / (phi_0 prod rho_O^g_O) = g^t, t in Z; d = deg D + mu + delta + t."""
    g = loc['g']; n = loc['n']; r0, ri = loc['roots0'], loc['rootsoo']
    S0s = []
    for m in submultisets(r0, k):
        gs, ph, sl = S_phi(r0, m, g, False); S0s.append((m, gs, ph, sl, -trop_bound(list(sl), n, False)))
    Sis = []
    for m in submultisets(ri, k):
        gs, ph, sl = S_phi(ri, m, g, True); Sis.append((m, gs, ph, sl, trop_bound(list(sl), n, True)))
    ranges = [range(ob['growth_range'][0], ob['growth_range'][1] + 1) for ob in loc['orbits']]
    classes = []
    for gv in itertools.product(*ranges):
        degD = 0; rho = QQ(1); dsum = 0; Dpts = []
        for oi, (ob, gO) in enumerate(zip(loc['orbits'], gv)):
            for j, e in pole_bounds(ob, gO).items():
                if e: Dpts.append((oi, j, e)); degD += ob['o']['deg'] * e
            rho *= ob['rho'] ** gO; dsum += gO * ob['o']['deg']
        for m0, gam0, phi0, sl0, mu in S0s:
            comp = []
            for mi, gami, phii, sli, delta in Sis:
                if gami != gam0 + dsum: continue
                t = qlog(g, phii / (phi0 * rho))
                if t is None: continue
                d = degD + mu + delta + t
                if d < 0: continue
                comp.append({'Soo': list(mi), 't': int(t), 'delta': int(delta), 'd': int(d)})
            classes.append({'S0': list(m0), 'growth': list(gv), 'gamma0': int(gam0), 'phi0': phi0, 'mu': int(mu),
                            'degD': int(degD), 'D_points': Dpts, 'compatible': comp,
                            'd': max([c['d'] for c in comp]) if comp else None})
    return classes, {'S0': len(S0s), 'Soo': len(Sis), 'growth_vectors': len(list(itertools.product(*ranges)))}


def class_ratio(loc, cls):
    """c'' = phi0 g^-mu x^gamma0 prod_O (pi_(a_O) / pi_(a_O)(0))^g_O in Q(x)."""
    g = loc['g']
    c = Kx(cls['phi0'] * QQ(g) ** (-cls['mu'])) * (Kx(X) ** cls['gamma0'])
    for ob, gO in zip(loc['orbits'], cls['growth']):
        c *= (Kx(ob['pa']) / ob['pa'][0]) ** gO
    return c


def class_D(loc, cls):
    D = Qx(1)
    for oi, j, e in cls['D_points']: D *= point_poly(loc['orbits'][oi]['can'], j, loc['g']) ** e
    return D


def compound_np(T, k, p, subsets=None):
    """Lambda^k T mod p (lexicographic k-subsets), T an int64 array; Laplace expansion along the first row index."""
    n = T.shape[0]
    if subsets is None: subsets = list(itertools.combinations(range(n), k))
    if k == 1: return T.copy() % p
    if k == 2:
        I = np.array(subsets); a, b = I[:, 0], I[:, 1]
        return (T[np.ix_(a, a)] * T[np.ix_(b, b)] % p - T[np.ix_(a, b)] * T[np.ix_(b, a)] % p) % p
    sub1 = list(itertools.combinations(range(n), k - 1)); pos = {s_: i for i, s_ in enumerate(sub1)}
    Lk1 = compound_np(T, k - 1, p, sub1)
    m = len(subsets); out = np.zeros((m, m), dtype=np.int64)
    rows_rest = np.array([pos[I[1:]] for I in subsets]); first = np.array([I[0] for I in subsets])
    for t in range(k):
        cols_rest = np.array([pos[J[:t] + J[t + 1:]] for J in subsets]); jt = np.array([J[t] for J in subsets])
        term = (T[np.ix_(first, jt)] * Lk1[np.ix_(rows_rest, cols_rest)]) % p
        out = (out + term) % p if t % 2 == 0 else (out - term) % p
    return out % p


def compound_via_complement(Tinv, detT, k, p, subsets, csub):
    """Lambda^k T from Lambda^(n-k) T^-1 (Jacobi): det T[I, J] = (-1)^(sum I + sum J) det T det T^-1[J', I']."""
    n = Tinv.shape[0]
    L = compound_np(Tinv, n - k, p, csub); pos = {s_: i for i, s_ in enumerate(csub)}
    comp = np.array([pos[tuple(sorted(set(range(n)) - set(I)))] for I in subsets])
    sg = np.array([(-1) ** (sum(I) % 2) for I in subsets], dtype=np.int64)
    out = (L[np.ix_(comp, comp)].T * np.outer(sg, sg)) % p
    return (out * int(detT)) % p


def mulmod(A, B, p):
    B1 = B >> 16; B0 = B & 0xFFFF
    return (((A @ B1) % p) * 65536 + (A @ B0)) % p


def orbit_matrix(P, g, k, c2, D, d, p, x0):
    """C's Lemma 9: M = sum_(j=0..d+1) e_j s_j Lambda^k T_j over F_p with T_j = C(x_(j-1)) ... C(x_0), x_j = x0 g^j,
    s_j = D(x_j)/D(x_0) prod_(i<j) c''(x_i)^-1, prod_(i=0..d) (T - g^i) = sum e_j T^j.  Raises ValueError when a
    hypothesis fails (ord_p g >= d + 2; p_n(x_j) != 0 (and p_0(x_j) for k > n/2), c''(x_j) in F_p^* for j <= d;
    D(x_j) != 0 for j <= d + 1)."""
    F = GF(p); n = len(P) - 1; gF = F(g)
    if order_of(g, p) < d + 2: raise ValueError('ord_p(g) < d + 2')
    num, den = c2.numerator(), c2.denominator()
    if any(QQ(a).denominator() % p == 0 for a in num.list() + den.list() + D.list()): raise ValueError('p divides a denominator')
    Pp = [Zx(c).change_ring(F) for c in P]; cn = num.change_ring(F); cd = den.change_ring(F); Dp = D.change_ring(F)
    subsets = list(itertools.combinations(range(n), k)); m = len(subsets)
    Pt = PolynomialRing(F, 'T'); Tt = Pt.gen(); e = prod(Tt - gF ** i for i in range(d + 1)).list()
    comp = 2 * k > n
    if comp: csub = list(itertools.combinations(range(n), n - k))
    Tm = np.eye(n, dtype=np.int64); detT = F(1); x = F(x0); s = F(1); D0 = Dp(x)
    if D0 == 0: raise ValueError('D(x0) = 0')
    Macc = np.zeros((m, m), dtype=np.int64)
    for j in range(d + 2):
        if Dp(x) == 0: raise ValueError('D vanishes on the orbit')
        coef = e[j] * s * Dp(x) / D0 if j < len(e) else F(0)
        if coef != 0:
            Lk = compound_via_complement(Tm, detT, k, p, subsets, csub) if comp else compound_np(Tm, k, p, subsets)
            Macc = (Macc + int(coef) * Lk) % p
        if j == d + 1: break
        lc = Pp[n](x); tc = Pp[0](x); a_, b_ = cn(x), cd(x)
        if lc == 0 or (comp and tc == 0): raise ValueError('lc/tc vanishes on the orbit')
        if a_ == 0 or b_ == 0: raise ValueError("c'' has a zero or pole on the orbit")
        s = s * b_ / a_
        if comp:
            Ci = np.zeros((n, n), dtype=np.int64); itc = 1 / tc
            for jj in range(1, n): Ci[jj, jj - 1] = 1
            for jj in range(n): Ci[0, jj] = int(-Pp[jj + 1](x) * itc)
            detT *= (-1) ** n * tc / lc
            Tm = mulmod(Tm, Ci, p)
        else:
            C = np.zeros((n, n), dtype=np.int64); ilc = 1 / lc
            for jj in range(n - 1): C[jj, jj + 1] = 1
            for jj in range(n): C[n - 1, jj] = int(-Pp[jj](x) * ilc)
            Tm = mulmod(C, Tm, p)
        x = x * gF
    return matrix(F, Macc.tolist())


def class_denominators(c2, D):
    return int(lcm([QQ(a).denominator() for a in c2.numerator().list() + c2.denominator().list() + D.list()] + [1]))


def rank_witness(P, g, k, c2, D, d, rng, tries=8):
    """(p, x0, rank, m, M) with p ~ 2^30, ord_p g >= d + 2, or None."""
    bad = class_denominators(c2, D); m = int(binomial(len(P) - 1, k))
    p = next_prime(2 ** 30 + rng.randrange(1, 10 ** 7))
    for _ in range(tries):
        while order_of(g, p) < d + 2 or bad % p == 0 or int(g) % p == 0 or content(P) % p == 0: p = next_prime(p + rng.randrange(1, 1000))
        x0 = rng.randrange(2, p)
        try:
            M = orbit_matrix(P, g, k, c2, D, d, p, x0)
            return int(p), int(x0), int(M.rank()), m, M
        except ValueError: p = next_prime(p + rng.randrange(1, 1000))
    return None


def plucker_vector(G, n, g):
    """(v, c_G): v_J = det of rows J of M (row i = coefficients of E^i mod G, i < n), exactly over Q(x)."""
    k = len(G) - 1; gk = Kx(G[k]); rows = [[Kx(1) if l == i else Kx(0) for l in range(k)] for i in range(k)]
    for i in range(k, n):
        prev = rows[-1]
        rows.append([(sig(prev[l - 1], g) if l >= 1 else Kx(0)) - sig(prev[k - 1], g) * Kx(G[l]) / gk for l in range(k)])
    M = matrix(Kx, rows)
    v = [M.matrix_from_rows(list(J)).det() for J in itertools.combinations(range(n), k)]
    return v, Kx((-1) ** k) * Kx(G[0]) / gk


def wedge_companion(P, k):
    n = len(P) - 1; C = matrix(Kx, n, n)
    for j in range(n - 1): C[j, j + 1] = 1
    for j in range(n): C[n - 1, j] = -Kx(P[j]) / Kx(P[n])
    subsets = list(itertools.combinations(range(n), k))
    return matrix(Kx, [[C.matrix_from_rows_and_columns(list(I), list(J)).det() for J in subsets] for I in subsets])


def resolve_class(P, g, k, cls, loc, G, name):
    """A class whose witness has a 1-dimensional kernel holds at most one right factor.  If the known right factor G (order
    k) gives a polynomial solution w* = h v_G (deg <= d) of c'' D sigma(w) = sigma(D) Lambda^k C w, the class holds G
    only.  Returns the record or None."""
    n = len(P) - 1; d = cls['d']; c2 = class_ratio(loc, cls); D = class_D(loc, cls)
    v, cG = plucker_vector(G, n, g)
    rho = Kx(sig(D, g)) * cG / (c2 * Kx(D))           # sigma(h) = rho h
    rn, rd = rho.numerator(), rho.denominator()
    # h(g x) rd(x) - rn(x) h(x) = 0, h = sum_{i<=d} h_i x^i
    deg = d + max(rn.degree(), rd.degree())
    Mat = matrix(QQ, deg + 1, d + 1)
    for i in range(d + 1):
        col = (QQ(g) ** i * rd - rn) * X ** i
        for t_, c_ in enumerate(col.list()): Mat[t_, i] = c_
    ker = Mat.right_kernel()
    if ker.dimension() != 1: return None
    h = Qx(list(ker.basis()[0]))
    w = [Kx(h) * vj for vj in v]
    if any(wj.denominator().degree() > 0 for wj in w): return None
    w = [Qx(wj) for wj in w]
    if max(wj.degree() for wj in w) > d: return None
    Wk = wedge_companion(P, k)
    lhs = vector(Kx, [c2 * Kx(D) * sig(wj, g) for wj in w]); rhs = Kx(sig(D, g)) * (Wk * vector(Kx, w))
    if lhs != rhs: return None
    return {'factor': name, 'h': rlist(h), 'w_degree': int(max(wj.degree() for wj in w)),
            'equation_checked': "c'' D sigma(w) = sigma(D) Lambda^k C w, w = h v_G, exactly over Q(x)"}


def class_json(cls, loc):
    return {'S0_multiplicities': cls['S0'], 'growth': cls['growth'], 'gamma0': cls['gamma0'], 'phi0': str(cls['phi0']),
            'mu_tropical': cls['mu'], 'degD': cls['degD'],
            'D_points_orbit_j_P': [[int(a) for a in t_] for t_ in cls['D_points']],
            'compatible_Soo': cls['compatible'], 'd': cls['d']}


def system_route(P, g, k, loc, rng, known=None, allow_resolution=False):
    """C's Theorem 7 at the tropical bounds: every class has a nonsingular witness (or, on Ahat_g, is resolved by a known
    right factor that does not kill J_g).  known = (G, name)."""
    t0 = time.time(); n = len(P) - 1
    classes, st = enumerate_classes(loc, k)
    recs = []; ok = True; notes = []
    for cls in classes:
        rec = class_json(cls, loc)
        if cls['d'] is None: rec['excluded_by'] = 'no compatible S_oo (F, Q or d >= 0 fails)'; recs.append(rec); continue
        c2 = class_ratio(loc, cls); D = class_D(loc, cls)
        wit = None
        for attempt in range(3):
            w_ = rank_witness(P, g, k, c2, D, cls['d'], rng)
            if w_ is None: break
            p, x0, rk, m, M = w_
            wit = {'p': p, 'x0': x0, 'm': m, 'rank': rk, 'd': cls['d']}
            if rk == m: break
        if wit is None: rec['excluded_by'] = None; rec['note'] = 'no witness prime'; ok = False
        elif wit['rank'] == wit['m']: rec['excluded_by'] = 'rank witness'; rec['witness'] = wit
        else:
            rec['witness'] = wit
            res = None
            if allow_resolution and known is not None and wit['rank'] == wit['m'] - 1 and len(known[0]) - 1 == k:
                res = resolve_class(P, g, k, cls, loc, known[0], known[1])
            if res is not None: rec['excluded_by'] = 'resolved'; rec['resolution'] = res
            else: rec['excluded_by'] = None; rec['note'] = 'rank %d < %d: unresolved' % (wit['rank'], wit['m']); ok = False
        recs.append(rec)
    cert = {'route': 'system', 'k': int(k), 'bounds': 'tropical mu, delta (C tropical.py); crude Cauchy-Binet pole bounds',
            'counts': st, 'classes': recs}
    return (cert if ok else None), {'classes': len(recs), 'seconds': time.time() - t0,
                                    'unresolved': sum(1 for r_ in recs if r_.get('excluded_by') is None)}


# ----------------------------------------------------------------------------------------------------------------------
# internal consistency: every certificate re-derived with the generator's own code (Sage matrices for Phi0)
# ----------------------------------------------------------------------------------------------------------------------
def check_common(doc, A, R, s, g):
    bad = []; com = doc['common']
    if [ilist(c) for c in A] != com['Ahat_g']: bad.append('Ahat_g differs')
    if not (com['lc_nonzero'] and com['tc_nonzero'] and A[-1] != 0 and A[0] != 0): bad.append('lc/tc')
    if sha(s) != com['J']['sha256_J_g']: bad.append('J hash')
    if not all(v == 0 for v in seq_apply(A, s, g)): bad.append('Ahat_g does not kill J_g')
    o0 = com['order0']; last = last_power_root(A[0], g)
    if o0['excluded'] and not ((0 if last is None else last + 1) <= o0['nonzero_index'] and s[o0['nonzero_index']] != 0):
        bad.append('order0 window')
    cf = com.get('cofactor')
    if cf and cf.get('ok'):
        Rj = [Zx(c) for c in cf['R']]; c0, c1, L = (Zx(cf['X'][k_]) for k_ in ('c0', 'c1', 'L'))
        n = len(Rj) - 1; r = len(A) - 1
        for i in range(r + 1):
            rhs = (Qx(c1) * sig(Rj[i - 1], g) if i >= 1 else 0) + (Qx(c0) * Qx(Rj[i]) if i <= n else 0)
            if Qx(L) * Qx(A[i]) != rhs: bad.append('L Ahat_g = (c1 E + c0) R fails at i=%d' % i); break
        last = last_power_root(c0, g); w1 = 0 if last is None else last + 1
        i = cf['RJ_nonzero_index']; v = seq_apply(Rj, s, g)
        if not (w1 == cf['window_start'] and i >= w1 and v[i] != 0 and str(v[i]) == cf['RJ_value']): bad.append('RJ window')
    return bad


def check_dcurv(c, P, g):
    bad = []; p, d, x0, k = c['p'], c['d'], c['x0'], c['k']
    h = hypotheses_modp(P, g, p)
    if not (h['p_prime'] and h['p_ndiv_g'] and h['d'] == d and h['p_ndiv_content'] and h['lc_nonzero_mod_p']): bad.append('hypotheses')
    cp = phi0_sage(P, g, p, d, x0).charpoly('t')
    if [int(a) for a in cp.list()] != c['charpoly_low_to_high']: bad.append('charpoly')
    pat, _ = pattern(cp)
    if pat != c['factor_degrees'] or k in subset_sums(pat): bad.append('pattern / subset sum')
    return bad


def check_squeeze(c, P, g):
    bad = []; k = c['k']; mp = c['modp']; p, d = mp['p'], mp['d']; F = GF(p)
    bd = char0_bound(P, g, k)
    if abs(bd['bound_deg_num_cG'] - c['char0']['bound_deg_num_cG']) > 1e-6: bad.append('char-0 bound')
    h = hypotheses_modp(P, g, p)
    if not (h['p_prime'] and h['p_ndiv_g'] and h['d'] == d and h['p_ndiv_content'] and h['lc_nonzero_mod_p']): bad.append('hypotheses')
    rp = mp['rigid_point']; x0 = rp['x0']
    if any(Zx(P[-1]).change_ring(F)(F(x0) * F(g) ** i) == 0 for i in range(d)): bad.append('Delta(x0) = 0')
    cp = phi0_sage(P, g, p, d, x0).charpoly('t')
    if [int(a) for a in cp.list()] != rp['charpoly_low_to_high']: bad.append('rigid point charpoly')
    if rigid_divisor(list(cp.factor()), k) is None: bad.append('not rigid')
    Px = PolynomialRing(F, 'x'); K = Px.fraction_field()
    cs = []
    for fc in mp['factor_c']:
        nu, de = Px(fc['num']), Px(fc['den'])
        if gcd(nu, de) != 1 or de.leading_coefficient() != 1: bad.append('factor not in lowest terms'); break
        cs.append(K(nu) / K(de))
    if len(cs) != k or any(r_ != 0 for r_ in rem_right_modp(modp_lists(P, p), cs, g, p)): bad.append('exact right division')
    dn = cs[0].numerator().degree() if cs else -1
    if dn != mp['deg_num_c0'] or not dn > bd['bound_deg_num_cG']: bad.append('degree %s vs bound %s' % (dn, bd['bound_deg_num_cG']))
    e = dn - max(bd['e0_range'][1], 0) - bd['deg_p0_minus_val_p0']          # exact: g^(2e) > Phi^2
    if bd['exact'] != c['char0']['exact'] or not (e > 0 and QQ(g) ** (2 * e) > QQ(bd['exact']['Phi_sq'])): bad.append('exact bound')
    return bad


def check_system(c, P, g, loc, known):
    bad = []; k = c['k']
    classes, _ = enumerate_classes(loc, k)
    if len(classes) != len(c['classes']): return ['class count %d != %d' % (len(classes), len(c['classes']))]
    for cls, rec in zip(classes, c['classes']):
        if class_json(cls, loc) != {kk: rec[kk] for kk in class_json(cls, loc)}: bad.append('class data'); continue
        if cls['d'] is None:
            if rec['excluded_by'] is None or 'no compatible' not in rec['excluded_by']: bad.append('class without S_oo')
            continue
        w = rec.get('witness')
        if w is None: bad.append('no witness'); continue
        M = orbit_matrix(P, g, k, class_ratio(loc, cls), class_D(loc, cls), cls['d'], w['p'], w['x0'])
        if M.rank() != w['rank'] or M.nrows() != w['m']: bad.append('witness rank'); continue
        if rec['excluded_by'] == 'rank witness' and w['rank'] != w['m']: bad.append('singular witness')
        if rec['excluded_by'] == 'resolved':
            if w['rank'] != w['m'] - 1 or known is None or resolve_class(P, g, k, cls, loc, known[0], known[1]) is None:
                bad.append('resolution')
        if rec['excluded_by'] is None: bad.append('unexcluded class')
    return bad


# ----------------------------------------------------------------------------------------------------------------------
# JSON: indented dicts, flat lists on one line
# ----------------------------------------------------------------------------------------------------------------------
def jdump(o, ind=0):
    sp = ' ' * ind
    if isinstance(o, dict):
        if not o: return '{}'
        items = [sp + ' ' + json.dumps(str(k)) + ': ' + jdump(v, ind + 1) for k, v in o.items()]
        return '{\n' + ',\n'.join(items) + '\n' + sp + '}'
    if isinstance(o, (list, tuple)):
        if all(not isinstance(v, (dict, list, tuple)) for v in o) or all(isinstance(v, (list, tuple)) and
                all(not isinstance(w, (dict, list, tuple)) for w in v) for v in o):
            return json.dumps(o, separators=(',', ':'), default=str)
        return '[\n' + ',\n'.join(sp + ' ' + jdump(v, ind + 1) for v in o) + '\n' + sp + ']'
    return json.dumps(o, default=str)


# ----------------------------------------------------------------------------------------------------------------------
# per knot
# ----------------------------------------------------------------------------------------------------------------------
def certify(knot, g, routes, seed=1, eps=None, direct=False):
    from jdb import JDB
    from qholo import load_J
    rng = random.Random(seed * 1000003 + int(g))
    t0 = time.time()
    u, meta = JDB().op(knot, 'A')
    if u is None or not meta.get('valid'): return None
    J, _ = load_J(knot)
    r = max(b for (b, j, e) in u)
    log('%s g=%s: order %d, %d terms, %d honest J' % (knot, g, r, len(u), len(J)))
    if eps is None: eps = eps_data(u, r)
    com, A, R, s = common_part(knot, g, u, meta, J)
    log('   common part %.1fs; kills J %s; cofactor %s' % (com['seconds'], com['Ahat_g_kills_J_g'],
                                                        com.get('cofactor', {}).get('ok')))
    doc = {'format': FORMAT, 'knot': knot, 'kind': 'A', 'g': int(g), 'order': r, 'generator': 'aj/mincert.py',
           'created': time.strftime('%Y-%m-%d %H:%M:%S'), 'eps': eps, 'common': com, 'orders': {}}
    adm = eps['admissible_orders'] if eps['horizontal'] else list(range(r))
    ok_g = com['lc_nonzero'] and com['tc_nonzero'] and com['Ahat_g_kills_J_g']
    cof = R is not None
    ops = {'Ahat_g': A, 'R': R}
    known = (R, 'R') if cof else None
    locs = {}
    target = lambda m: ('R', m - 1) if (cof and m >= 2 and not direct) else ('Ahat_g', m)
    dcR, dcA = {}, {}
    if ok_g and 'dcurv' in routes:
        if cof and not direct: dcR, info = dcurv_scan(R, g, [m - 1 for m in adm if m >= 2], rng); log('   dcurv on R: %s excluded (%s)' % (sorted(dcR), info))
        rest = [m for m in adm if m >= 1 and not (cof and m >= 2 and m - 1 in dcR)]
        if rest: dcA, info = dcurv_scan(A, g, rest, rng); log('   dcurv on Ahat_g: %s excluded (%s)' % (sorted(dcA), info))
    for m in adm:
        tm = time.time()
        if not ok_g: doc['orders'][str(m)] = {'route': None, 'note': 'specialisation hypotheses fail at this g'}; continue
        if m == 0:
            doc['orders']['0'] = {'route': 'order0', 'see': 'common.order0'} if com['order0']['excluded'] else {'route': None}
            continue
        cert = None; notes = []
        if cof and m >= 2 and m - 1 in dcR: cert = dict(dcR[m - 1], operator='R')
        elif m in dcA: cert = dict(dcA[m], operator='Ahat_g')
        name, k = target(m); P = ops[name]
        if cert is None and 'squeeze' in routes:
            log('   m=%d: squeeze on %s k=%d' % (m, name, k))
            cert, info = squeeze_route(P, g, k, rng)
            if cert: cert['operator'] = name
            else: notes.append(info.get('note'))
        if cert is None and 'system' in routes:
            if name not in locs:
                locs[name] = local_data(P, g); log('   local data of %s: %.1fs' % (name, locs[name]['seconds']))
            cert, info = system_route(P, g, k, locs[name], rng, known=known if name == 'Ahat_g' else None,
                                      allow_resolution=(name == 'Ahat_g'))
            log('   m=%d: system on %s k=%d: %s (%s)' % (m, name, k, 'excluded' if cert else 'OPEN', info))
            if cert: cert['operator'] = name; cert['local_data'] = local_json(locs[name])
            else: notes.append('system: %d unresolved classes' % info['unresolved'])
        if cert is None: cert = {'route': None, 'notes': notes}
        cert['seconds'] = time.time() - tm
        doc['orders'][str(m)] = cert
    open_orders = [int(m) for m, c in doc['orders'].items() if c.get('route') is None]
    doc['open_orders'] = open_orders
    doc['order_exclusions_complete'] = bool(ok_g and not open_orders)
    doc['status'] = ('CHECK' if not ok_g else 'CONDITIONAL (annihilation unproved; q=%s)' % g
                     if not open_orders else 'open orders %s' % open_orders)
    doc['annihilation_proved'] = False
    doc['certified_minimal'] = False
    doc['seconds'] = time.time() - t0
    return doc, {'A': A, 'R': R, 's': s, 'g': g, 'ops': ops, 'locs': locs, 'known': known, 'u': u}


def _check_order(doc, m, c, ops, known, g, common_bad):
    rt = c['route']
    if rt == 'order0': return [] if doc['common']['order0']['excluded'] and m == '0' and not common_bad else ['order0']
    P = ops[c['operator']]
    if c['operator'] == 'R' and not (int(m) >= 2 and c['k'] == int(m) - 1 and P is not None): return ['cofactor route']
    if c['operator'] == 'Ahat_g' and c['k'] != int(m): return ['k != m']
    if rt == 'dcurv': return check_dcurv(c, P, g)
    if rt == 'squeeze': return check_squeeze(c, P, g)
    if rt == 'system':
        loc = local_data(P, g)
        if local_json(loc) != c['local_data']: return ['local data']
        return check_system(c, P, g, loc, known if c['operator'] == 'Ahat_g' else None)
    return ['unknown route']


def check_eps(doc, u):
    """eps re-derived from the store; unit * prod f^mult = eps; every f irreducible over Q; the admissible set."""
    bad = []; e = doc['eps']; r = doc['order']
    if u is not None and eps_data(u, r) != e: bad.append('eps differs from the store')
    R2 = PolynomialRing(QQ, 'M,L'); M, L = R2.gens()
    poly = lambda ts: sum(QQ(c) * M ** a * L ** b for a, b, c in ts)
    E = poly(e['eps_terms_M_L_c']); prod_ = QQ(e['unit'])
    sums = {0}
    for f in e['factors']:
        F = poly(f['terms_M_L_c']); prod_ *= F ** f['multiplicity']
        fl = list(F.factor())
        if not (len(fl) == 1 and fl[0][1] == 1) or F.degree(L) != f['L_degree'] or F.degree(M) != f['M_degree']: bad.append('factor')
        if f['L_degree'] > 0: sums = {a + i * f['L_degree'] for a in sums for i in range(f['multiplicity'] + 1)}
    if prod_ != E: bad.append('product of the factors != eps')
    adm = sorted(a for a in sums if a < r) if e['horizontal'] else list(range(r))
    if adm != e['admissible_orders']: bad.append('admissible orders')
    return bad


def self_check(doc, ctx):
    """Re-derive every certificate of doc (as re-read from its JSON text) with the generator's own code."""
    t0 = time.time(); g = ctx['g']; bad = {}
    try: b = check_common(doc, ctx['A'], ctx['R'], ctx['s'], g)
    except Exception as ex: b = ['exception %s: %s' % (type(ex).__name__, ex)]
    if b: bad['common'] = b
    try: b = check_eps(doc, ctx.get('u'))
    except Exception as ex: b = ['exception %s: %s' % (type(ex).__name__, ex)]
    if b: bad['eps'] = b
    cf = doc['common'].get('cofactor') or {}
    Rdoc = [Zx(c) for c in cf['R']] if cf.get('ok') and 'R' in cf and 'common' not in bad else None   # R as written, if it checked
    ops = {'Ahat_g': ctx['A'], 'R': Rdoc}
    known = (Rdoc, 'R') if Rdoc is not None else None
    for m, c in doc['orders'].items():
        if c.get('route') is None: continue
        try: b = _check_order(doc, m, c, ops, known, g, 'common' in bad)
        except Exception as ex: b = ['exception %s: %s' % (type(ex).__name__, str(ex)[:200])]
        if b: bad[m] = b
    if sorted(int(m) for m in doc['orders']) != sorted(doc['eps']['admissible_orders']): bad['orders'] = ['keys != admissible']
    return {'ok': not bad, 'failures': bad, 'seconds': time.time() - t0}


def summary(doc):
    parts = []
    for m, c in sorted(doc['orders'].items(), key=lambda t: int(t[0])):
        rt = c.get('route')
        if rt is None: parts.append('%s:OPEN' % m)
        elif rt == 'order0': parts.append('%s:order0' % m)
        else: parts.append('%s:%s(%s k=%d)' % (m, rt, c['operator'].replace('_g', ''), c['k']))
    return '%-5s g=%d r=%2d  %-28s %s | %s  (%.0fs)' % (doc['knot'], doc['g'], doc['order'], doc['status'],
                                                        'self-check ok' if doc['self_check']['ok'] else 'SELF-CHECK FAILED',
                                                        ' '.join(parts), doc['seconds'])


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('knots', nargs='+')
    ap.add_argument('--q', default='2')
    ap.add_argument('--routes', default='dcurv,squeeze,system')
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--direct', action='store_true', help='cross-check: every order on Ahat_g itself (k = m), no cofactor route')
    ap.add_argument('--tag', default='', help='output out/mincert/<knot>_g<g><tag>.json')
    a = ap.parse_args()
    os.chdir(REPO)
    os.makedirs(OUT, exist_ok=True)
    import ore_patch
    routes = set(a.routes.split(','))
    lines = []; failed = []
    for knot in a.knots:
        eps = None
        for g in [int(v) for v in a.q.split(',')]:
            ore_patch.check_q(QQ(g))
            res = certify(knot, g, routes, a.seed, eps, a.direct)
            if res is None: log('%s: no valid Ahat in the store' % knot); continue
            doc, ctx = res; eps = doc['eps']
            doc['self_check'] = self_check(json.loads(jdump(doc)), ctx)
            doc['options'] = {'routes': sorted(routes), 'direct': a.direct, 'seed': a.seed}
            fn = os.path.join(OUT, '%s_g%d%s.json' % (knot, g, a.tag))
            open(fn, 'w').write(jdump(doc) + '\n')
            line = summary(doc); lines.append(line); log(line)
            if not doc['self_check']['ok']: failed.append('%s g=%d: %s' % (knot, g, doc['self_check']['failures']))
    print('\n' + '\n'.join(lines))
    if failed: print('SELF-CHECK FAILURES:\n' + '\n'.join(failed))
    sys.exit(1 if failed else 0)
