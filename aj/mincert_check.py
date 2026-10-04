#!/usr/bin/env sage -python
"""Independent checker for the minimality certificates `out/mincert/<knot>_g<g>.json` (format `mincert/1`).

Written from `aj/MINCERT_FORMAT.md` and the mathematics of the casmin reports (A: d-curvature; B, E: the squeeze;
C: Theorem 7 and the orbit-evaluation witness, Lemmas 8-9; P1 section 3: rigidity without squarefreeness and resolved
classes). It shares no code with the generator `aj/mincert.py` (not read, not imported) nor with the casmin scratch
scripts. The only trusted inputs are the stored Ahat (`jdb.JDB().op(knot, 'A')`) and the honest coloured Jones values
(`qholo.load_J`); every other number in a certificate is re-derived here or checked by exact arithmetic. Fields the
format calls informational, and `self_check`, are ignored. No ore_algebra.

What is re-derived, per certificate:
  common   Ahat_g (specialisation at q = g, primitive), lc/tc != 0, J_g and its hash, Ahat_g J_g = 0 on the honest range,
           the order-0 window, the identity L a_i = c1 sigma(r_(i-1)) + c0 r_i, the window of X and R J_g != 0 past it,
           eps (valuations, horizontality, the polynomial), its factorisation over Q, the admissible orders;
  dcurv    Phi0(x0) (Delta-scaled column companions, product C0(x0) C0(g x0) ... C0(g^(d-1) x0)) over F_p, its charpoly,
           the factor-degree pattern, and that k is not a subset sum;
  squeeze  the characteristic-0 bound (Newton hulls, twisted edge polynomials factored over Q, all degree-k choices,
           exact Phi^2), the rigid point (unique degree-k divisor coprime to its cofactor), the exact right division
           of P mod p by the certificate's factor, deg num c_0, and g^(2e) > Phi^2;
  system   the complete class list of Theorem 7 (orbits, window unimodularity, crude pole bounds, tropical mu/delta,
           (F), (Q), d) compared with the certificate's (a missing class is a failure), and every rank witness rebuilt
           (M = sum e_j s_j D(x_j)/D(x_0) Lambda^k T_j over F_p; Lambda^k by products of k-th compounds of companion
           matrices, not by Jacobi) and its rank; resolved classes: w = h v_R checked exactly in (*).

    sage -python aj/mincert_check.py                          # the 14 certificates out/mincert/<knot>_g{2,3}.json
    sage -python aj/mincert_check.py out/mincert/8_11_g2.json # any list of files
    sage -python aj/mincert_check.py --json verdicts.json     # also write the verdicts

Minimality is conditional on all-index annihilation and the actual sequence-value
bindings, neither of which finite windows establish. Exit status 0 iff every
requested check passes. A debugging subset never establishes full order coverage.
"""
import sys, os, json, hashlib, itertools, argparse, time, math

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '..'))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, 'skein'))

import numpy as np
from sage.all import QQ, ZZ, GF, PolynomialRing, matrix, identity_matrix, is_prime, gcd, lcm, Integer, binomial, RealField

QX = PolynomialRing(QQ, 'x'); XQ = QX.gen()
ZX = PolynomialRing(ZZ, 'x')
QT = PolynomialRing(QQ, 'T'); TQ = QT.gen()
QML = PolynomialRing(QQ, ['M', 'L'])
KX = QX.fraction_field()
RF = RealField(200)

DEFAULT_KNOTS = ['3_1', '4_1', '6_2', '7_4', '7_7', '8_5', '8_11']


class CheckFail(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise CheckFail(msg)


# ----------------------------------------------------------------------------------------------------------------------
# parsing (format section 2)
# ----------------------------------------------------------------------------------------------------------------------
def is_int(v):
    return isinstance(v, int) and not isinstance(v, bool)


def rat(s):
    need(isinstance(s, str), "rational must be a string, got %r" % (s,))
    try:
        v = QQ(s)
    except Exception:
        raise CheckFail("not a rational: %r" % s)
    need(str(v) == s, "rational %r is not in lowest terms / canonical form" % s)
    return v


def zpoly(lst):
    need(isinstance(lst, list) and all(is_int(c) for c in lst), "Z[x] polynomial must be a list of integers")
    return ZX(lst)


def qpoly(lst, R=QX):
    need(isinstance(lst, list), "Q[x] polynomial must be a list")
    return R([rat(c) for c in lst])


def fpoly(lst, p, Fx):
    need(isinstance(lst, list) and all(is_int(c) and 0 <= c < p for c in lst), "F_p[x] polynomial: integers in [0, p)")
    return Fx(lst)


def sigma(f, g):
    """f(x) -> f(g x) for a univariate polynomial (any coefficient ring containing g)."""
    return f.parent()([c * g ** i for i, c in enumerate(f.list())])


def sigma_frac(f, g):
    return sigma(f.numerator(), g) / sigma(f.denominator(), g)


# ----------------------------------------------------------------------------------------------------------------------
# small exact helpers
# ----------------------------------------------------------------------------------------------------------------------
def power_exponent(n, g):
    """k >= 0 with n = g^k (n a positive integer), else None."""
    n = Integer(n); g = Integer(g)
    if n <= 0:
        return None
    k = 0
    while n % g == 0:
        n //= g; k += 1
    return k if n == 1 else None


def rational_log(r, g):
    """t in Z with r = g^t (r a positive rational), else None."""
    r = QQ(r)
    if r <= 0:
        return None
    a = power_exponent(r.numerator(), g)
    b = power_exponent(r.denominator(), g)
    if a is None or b is None:
        return None
    return a - b


def last_power_root(f, g):
    """max{k >= 0 : f(g^k) = 0}, None if none (f a nonzero polynomial over Z or Q)."""
    need(f != 0, "zero polynomial where a nonzero one is required")
    ks = []
    for rho, _ in QX(f).roots(QQ):
        if rho > 0 and rho.denominator() == 1:
            k = power_exponent(rho.numerator(), g)
            if k is not None:
                ks.append(k)
    return max(ks) if ks else None


def subset_sums(degs):
    s = {0}
    for d in degs:
        s |= {x + d for x in s}
    return s


def content_of(P):
    c = Integer(0)
    for f in P:
        for a in f.list():
            c = gcd(c, Integer(a))
    return c


def ord_mod(g, p):
    return int(GF(p)(g).multiplicative_order())


def apply_op(P, s, g, k):
    """(P s)(k) = sum_i p_i(g^k) s(k + i)."""
    x = Integer(g) ** k
    return sum(P[i](x) * s[k + i] for i in range(len(P)))


# ----------------------------------------------------------------------------------------------------------------------
# k-th compound of a row companion matrix (C[j, j+1] = 1, C[n-1, l] = c_l); lexicographic k-subsets.
#   rows I not containing n-1: the single entry 1 at J = I + 1;
#   rows I = I' + {n-1}: J = (I' + 1) + {l}, l not in I' + 1, entry (-1)^(k-1+pos(l in J)) c_l.
# Checked against determinants of submatrices by `selftest_compound` at start-up.
# ----------------------------------------------------------------------------------------------------------------------
class Compound:
    def __init__(self, n, k):
        self.n, self.k = n, k
        self.combos = list(itertools.combinations(range(n), k))
        self.m = len(self.combos)
        idx = {c: i for i, c in enumerate(self.combos)}
        self.t1_dst, self.t1_src = [], []
        self.t2 = {l: ([], [], []) for l in range(n)}
        for I in self.combos:
            if I[-1] != n - 1:
                self.t1_dst.append(idx[I]); self.t1_src.append(idx[tuple(i + 1 for i in I)])
            else:
                Ip = [i + 1 for i in I[:-1]]
                for l in range(n):
                    if l in Ip:
                        continue
                    J = tuple(sorted(Ip + [l])); pos = J.index(l)
                    dst, src, sg = self.t2[l]
                    dst.append(idx[I]); src.append(idx[J]); sg.append(1 if (k - 1 + pos) % 2 == 0 else -1)
        self.t1_dst = np.array(self.t1_dst, dtype=np.int64); self.t1_src = np.array(self.t1_src, dtype=np.int64)
        self.t2 = {l: (np.array(a, dtype=np.int64), np.array(b, dtype=np.int64), np.array(c, dtype=np.int64))
                   for l, (a, b, c) in self.t2.items() if a}

    def dense(self, cs, zero, one):
        """Lambda^k C as a list of rows, entries in the ring of cs."""
        M = [[zero] * self.m for _ in range(self.m)]
        for a, b in zip(self.t1_dst, self.t1_src):
            M[int(a)][int(b)] = one
        for l, (dst, src, sg) in self.t2.items():
            for a, b, s in zip(dst, src, sg):
                M[int(a)][int(b)] = cs[l] if s == 1 else -cs[l]
        return M

    def apply_modp(self, cs, Xm, p):
        """(Lambda^k C) @ Xm mod p, Xm an m x m int64 array with entries in [0, p), p < 2^31."""
        new = np.zeros_like(Xm)
        if len(self.t1_dst):
            new[self.t1_dst] = Xm[self.t1_src]
        for l, (dst, src, sg) in self.t2.items():
            coef = (sg * (int(cs[l]) % p)) % p
            new[dst] = (new[dst] + (coef[:, None] * Xm[src]) % p) % p
        return new


def selftest_compound():
    p = 1000003; F = GF(p)
    import random
    rnd = random.Random(7)
    for n in range(2, 7):
        for k in range(1, n):
            cs = [F(rnd.randrange(p)) for _ in range(n)]
            C = matrix(F, n, n)
            for j in range(n - 1):
                C[j, j + 1] = 1
            for l in range(n):
                C[n - 1, l] = cs[l]
            cp = Compound(n, k)
            D = cp.dense(cs, F(0), F(1))
            for a, I in enumerate(cp.combos):
                for b, J in enumerate(cp.combos):
                    assert C.matrix_from_rows_and_columns(list(I), list(J)).det() == D[a][b], (n, k, I, J)
            Y = np.array([[rnd.randrange(p) for _ in range(cp.m)] for _ in range(cp.m)], dtype=np.int64)
            got = cp.apply_modp([int(c) for c in cs], Y, p)
            ref = matrix(F, D) * matrix(F, Y.tolist())
            assert matrix(F, got.tolist()) == ref, (n, k)


# ----------------------------------------------------------------------------------------------------------------------
# inputs: the stored Ahat and the honest J values
# ----------------------------------------------------------------------------------------------------------------------
_CACHE = {}


def load_inputs(knot):
    if knot in _CACHE:
        return _CACHE[knot]
    from jdb import JDB
    from qholo import load_J
    u, meta = JDB().op(knot, 'A')
    J, _ = load_J(knot)
    _CACHE[knot] = (u, meta, J)
    return _CACHE[knot]


def ahat_g_from_store(u, g):
    """(primitive a_b list, scale s, r, raw nonzero?) per format section 2."""
    g = Integer(g)
    emin = min(e for (_, _, e) in u)
    r = max(b for (b, _, _) in u)
    acc = [dict() for _ in range(r + 1)]
    pw = {}
    for (b, j, e), c in u.items():
        t = e - emin
        if t not in pw:
            pw[t] = g ** t
        acc[b][j] = acc[b].get(j, 0) + Integer(c) * pw[t]
    raw = [QX({j: c for j, c in a.items() if c}) for a in acc]
    den = lcm([Integer(1)] + [c.denominator() for f in raw for c in f.list()])
    ints = [ZX(f * den) for f in raw]
    cont = content_of(ints)
    need(cont != 0, "Ahat_g is zero")
    lc = ints[r].leading_coefficient() if ints[r] != 0 else None
    sign = 1 if (lc is None or lc > 0) else -1
    prim = [ZX([c // (sign * cont) for c in f.list()]) for f in ints]
    scale = QQ(sign * cont) / den
    return prim, scale, r


def J_at_g(J, g):
    out = []
    G = QQ(g)
    for Jn in J:
        s = QQ(0)
        for e, c in Jn.items():
            s += QQ(c) * G ** int(e)
        out.append(s)
    return out


def sha_J(Jg):
    return hashlib.sha256("\n".join(str(v) for v in Jg).encode('utf-8')).hexdigest()


# ----------------------------------------------------------------------------------------------------------------------
# eps (format section 3)
# ----------------------------------------------------------------------------------------------------------------------
def eps_check(cert, u, r):
    """Returns (my admissible set, summary). Raises CheckFail on any disagreement."""
    E = cert.get('eps'); need(isinstance(E, dict), "no eps block")
    Rq = PolynomialRing(ZZ, 'q'); q = Rq.gen()
    emin = min(e for (_, _, e) in u)
    jmin = min(j for (_, j, _) in u)
    cells = {}
    for (b, j, e), c in u.items():
        cells.setdefault((b, j), {})
        cells[(b, j)][e - emin] = cells[(b, j)].get(e - emin, 0) + int(c)
    val = {}
    for key, d in cells.items():
        f = Rq({t: c for t, c in d.items() if c})
        if f == 0:
            continue
        v = 0
        while f(1) == 0:
            f = f // (q - 1); v += 1
        val[key] = (v, f(1))
    vpb = [None] * (r + 1)
    for (b, j), (v, _) in val.items():
        vpb[b] = v if vpb[b] is None else min(vpb[b], v)
    vmin = min(v for v in vpb if v is not None)
    horizontal = (vpb[0] == vmin and vpb[r] == vmin)
    need(E.get('valuations_per_b') == vpb, "eps valuations_per_b %s != recomputed %s" % (E.get('valuations_per_b'), vpb))
    need(E.get('vmin') == vmin, "eps vmin %s != %s" % (E.get('vmin'), vmin))
    need(E.get('horizontal') == horizontal, "eps horizontal flag differs")
    need(E.get('jmin') == jmin, "eps jmin differs")
    terms = {}
    for (b, j), (v, c) in val.items():
        if v == vmin and c != 0:
            terms[(j - jmin, b)] = QQ(c)
    cterms = {}
    for t in E.get('eps_terms_M_L_c', []):
        need(isinstance(t, list) and len(t) == 3 and is_int(t[0]) and is_int(t[1]), "bad eps term %r" % (t,))
        cterms[(t[0], t[1])] = cterms.get((t[0], t[1]), QQ(0)) + rat(t[2])
    cterms = {k: v for k, v in cterms.items() if v != 0}
    need(cterms == terms, "eps polynomial differs from the one recomputed from the store (%d vs %d terms)"
         % (len(cterms), len(terms)))
    M, L = QML.gens()
    eps = sum(c * M ** a * L ** b for (a, b), c in terms.items())
    # certificate's factorisation: product identity
    unit = rat(E.get('unit'))
    cf = []
    prod = QML(unit)
    for fac in E.get('factors', []):
        f = sum(rat(c) * M ** a * L ** b for a, b, c in fac['terms_M_L_c'])
        e = fac['multiplicity']
        need(is_int(e) and e >= 1, "bad factor multiplicity")
        need(fac.get('L_degree') == f.degree(L) and fac.get('M_degree') == f.degree(M), "factor L/M degree field wrong")
        prod *= f ** e
        cf.append((f / f.lc(), e))
    need(prod == eps, "eps != unit * prod f^mult for the certificate's factors")
    # my factorisation over Q: each certificate factor must be irreducible (same multiset up to scalars)
    mine = [(f / f.lc(), e) for f, e in eps.factor()]
    need(sorted(map(str, mine)) == sorted(map(str, cf)),
         "certificate's eps factors are not the irreducible factorisation over Q")
    Ldegs = sorted(sum([[f.degree(L)] * e for f, e in mine if f.degree(L) > 0], []))
    need(E.get('L_degrees_with_multiplicity') is None or sorted(E['L_degrees_with_multiplicity']) == Ldegs,
         "L_degrees_with_multiplicity differs")
    adm = sorted(s for s in subset_sums(Ldegs) if s < r) if horizontal else list(range(r))
    cadm = E.get('admissible_orders')
    need(isinstance(cadm, list) and set(adm) <= set(cadm),
         "admissible orders %s miss recomputed %s" % (cadm, adm))
    note = "" if sorted(cadm) == adm else " (certificate lists extra orders %s)" % sorted(set(cadm) - set(adm))
    return adm, "eps vmin %d, horizontal %s, L-degrees %s, admissible %s%s" % (vmin, horizontal, Ldegs, adm, note)


# ----------------------------------------------------------------------------------------------------------------------
# common part (format section 4)
# ----------------------------------------------------------------------------------------------------------------------
def check_common(cert, u, meta, J):
    """Returns a dict with the verified data (Ahat_g, R, Jg, cofactor_ok, admissible) and a list of summary lines."""
    g = cert.get('g'); need(is_int(g) and g >= 2, "g must be an integer >= 2")
    C = cert.get('common'); need(isinstance(C, dict), "no common block")
    need(C.get('g') == g, "common.g differs")
    A, scale, r = ahat_g_from_store(u, g)
    need(cert.get('order') == r and C.get('order') == r, "order differs from the store (r = %d)" % r)
    lines = []
    cA = C.get('Ahat_g'); need(isinstance(cA, list) and len(cA) == r + 1, "Ahat_g has the wrong length")
    need([zpoly(l) for l in cA] == A, "Ahat_g differs from the specialisation of the stored Ahat (store id %s)"
         % meta.get('id'))
    need(rat(C.get('Ahat_g_scale')) == scale, "Ahat_g_scale differs")
    need(A[r] != 0, "lc of Ahat vanishes at q = g"); need(A[0] != 0, "tc of Ahat vanishes at q = g")
    need(C.get('lc_nonzero') is True and C.get('tc_nonzero') is True, "lc/tc flags not true")
    lines.append("Ahat_g = store id %s specialised (order %d, x-degree %d), lc, tc != 0"
                 % (meta.get('id'), r, max(f.degree() for f in A)))
    # J
    Jg = J_at_g(J, g); NJ = len(Jg)
    Jc = C.get('J') or {}
    need(Jc.get('honest') == NJ, "J.honest %s != %d honest values" % (Jc.get('honest'), NJ))
    need(Jc.get('sha256_J_g') == sha_J(Jg), "sha256 of J_g differs")
    for k in range(NJ - r):
        need(apply_op(A, Jg, g, k) == 0, "Ahat_g J_g != 0 at k = %d" % k)
    need(C.get('Ahat_g_kills_J_g') is True, "Ahat_g_kills_J_g flag not true")
    lines.append("J_g: %d honest values, hash ok; (Ahat_g J_g)(k) = 0 for k = 0..%d" % (NJ, NJ - 1 - r))
    # order 0
    o0 = C.get('order0') or {}
    lt = last_power_root(A[0], g)
    ws = 0 if lt is None else lt + 1
    need(o0.get('last_tc_power_root') == lt, "order0.last_tc_power_root %s != %s" % (o0.get('last_tc_power_root'), lt))
    need(o0.get('window_start') == ws, "order0.window_start differs")
    ni = o0.get('nonzero_index')
    order0_ok = is_int(ni) and ws <= ni < NJ and Jg[ni] != 0 and o0.get('excluded') is True
    # cofactor
    cof = C.get('cofactor') or {}
    info = dict(A=A, r=r, Jg=Jg, NJ=NJ, g=g, order0_ok=order0_ok, order0_window=ws, order0_index=ni,
                cofactor_ok=False, R=None)
    if cof.get('ok'):
        R = [zpoly(l) for l in cof['R']]
        need(len(R) == r and R[-1] != 0, "cofactor R must have order r - 1")
        Xc = cof['X']
        c0, c1, Lp = zpoly(Xc['c0']), zpoly(Xc['c1']), zpoly(Xc['L'])
        need(c1 != 0, "X.c1 = 0"); need(Lp != 0, "X.L = 0 (identity would be vacuous)"); need(c0 != 0, "X.c0 = 0")
        for i in range(r + 1):
            rim1 = R[i - 1] if 1 <= i <= r else ZX(0)
            ri = R[i] if 0 <= i <= r - 1 else ZX(0)
            need(Lp * A[i] == c1 * sigma(rim1, g) + c0 * ri, "L a_i != c1 sigma(r_(i-1)) + c0 r_i at i = %d" % i)
        lc0 = last_power_root(c0, g)
        wsX = 0 if lc0 is None else lc0 + 1
        need(cof.get('window_start') == wsX, "cofactor.window_start %s != %s" % (cof.get('window_start'), wsX))
        v = [apply_op(R, Jg, g, k) for k in range(NJ - (r - 1))]
        for k in range(len(v) - 1):
            need(c1(Integer(g) ** k) * v[k + 1] + c0(Integer(g) ** k) * v[k] == 0, "X (R J_g) != 0 at %d" % k)
        idx = cof.get('RJ_nonzero_index')
        need(is_int(idx) and wsX <= idx < len(v), "RJ_nonzero_index outside [window_start, honest range)")
        need(v[idx] != 0 and rat(cof.get('RJ_value')) == v[idx], "R J_g at the index is zero or differs from RJ_value")
        info.update(cofactor_ok=True, R=R)
        lines.append("cofactor: L Ahat_g = (c1 E + c0) R exactly (ord R = %d, deg R = %d); window of X starts at %d; "
                     "(R J_g)(%d) = %s != 0" % (r - 1, max(f.degree() for f in R), wsX, idx,
                                                 str(v[idx]) if len(str(v[idx])) < 30 else str(v[idx])[:25] + '...'))
    else:
        lines.append("cofactor: not available (cofactor route unusable)")
    adm, eps_line = eps_check(cert, u, r)
    lines.append(eps_line)
    info['admissible'] = adm
    return info, lines


# ----------------------------------------------------------------------------------------------------------------------
# d-curvature (format 5.2)
# ----------------------------------------------------------------------------------------------------------------------
def modp_hypotheses(P, g, p, d_claim):
    need(is_int(p) and is_prime(p), "p = %r is not prime" % (p,))
    need(g % p != 0, "p divides g")
    d = ord_mod(g, p)
    need(d_claim == d, "d = %s but ord_p(g) = %d" % (d_claim, d))
    need(content_of(P) % p != 0, "p divides the content of P")
    need(any(Integer(c) % p for c in P[-1].list()), "lc(P) = 0 mod p")
    return d


def phi0_at(P, g, p, d, x0):
    """Phi0(x0) = C0(x0) C0(g x0) ... C0(g^(d-1) x0) over F_p; C0[j+1, j] = p_n, C0[i, n-1] = -p_i."""
    F = GF(p); Fx = PolynomialRing(F, 'x'); n = len(P) - 1
    Pp = [Fx(f) for f in P]
    Phi = identity_matrix(F, n)
    z = F(x0)
    for _ in range(d):
        vals = [f(z) for f in Pp]
        C0 = matrix(F, n, n)
        for j in range(n - 1):
            C0[j + 1, j] = vals[n]
        for i in range(n):
            C0[i, n - 1] = -vals[i]
        Phi = Phi * C0
        z = z * g
    return Phi


def check_dcurv(P, g, k, rec):
    n = len(P) - 1
    p = rec.get('p')
    d = modp_hypotheses(P, g, p, rec.get('d'))
    x0 = rec.get('x0'); need(is_int(x0) and 0 <= x0 < p, "x0 not in F_p")
    chi = phi0_at(P, g, p, d, x0).charpoly('T')
    need(isinstance(rec.get('charpoly_low_to_high'), list) and [int(c) for c in chi.list()] == rec['charpoly_low_to_high'],
         "charpoly of Phi0(x0) differs")
    pattern = sorted(f.degree() for f, e in chi.factor() for _ in range(e))
    need(sorted(rec.get('factor_degrees') or []) == pattern, "factor pattern %s != recomputed %s"
         % (rec.get('factor_degrees'), pattern))
    sums = subset_sums(pattern)
    if rec.get('subset_sums') is not None:
        need(sorted(rec['subset_sums']) == sorted(sums), "subset_sums field differs")
    need(k not in sums, "k = %d IS a subset sum of the pattern %s" % (k, pattern))
    return "dcurv on order-%d operator, k=%d: p=%d d=%d x0=%d pattern %s" % (n, k, p, d, x0, pattern)


# ----------------------------------------------------------------------------------------------------------------------
# Newton hulls, twisted edge polynomials, degree-k choices (format 5.3 "Exponents"; C Theorem 5)
# ----------------------------------------------------------------------------------------------------------------------
def lower_hull(pts):
    """Vertices of the lower convex hull of points (x, y) sorted by x (x distinct)."""
    h = []
    for pt in pts:
        while len(h) >= 2 and (h[-1][0] - h[-2][0]) * (pt[1] - h[-2][1]) - (h[-1][1] - h[-2][1]) * (pt[0] - h[-2][0]) <= 0:
            h.pop()
        h.append(pt)
    return h


def edge_entries(P, g, at_inf):
    """[{gamma, f (monic irreducible in Q[T]), deg, mult}] per edge; gamma = -slope (must be an integer)."""
    pts = []
    for b, pb in enumerate(P):
        pb = QX(pb)
        if pb == 0:
            continue
        if at_inf:
            pts.append((b, QQ(pb.degree()), pb.leading_coefficient()))
        else:
            v = pb.valuation(); pts.append((b, QQ(v), pb[v]))
    if at_inf:
        hv = [(b, -y) for (b, y) in lower_hull([(b, -y) for (b, y, _) in pts])]
    else:
        hv = lower_hull([(b, y) for (b, y, _) in pts])
    G = QQ(g); out = []
    for (b0, y0), (b1, y1) in zip(hv, hv[1:]):
        s = (y1 - y0) / (b1 - b0)
        need(s.denominator() == 1, "fractional slope %s (not supported by the format)" % s)
        gamma = int(-s)
        on = [(b, c) for (b, y, c) in pts if b0 <= b <= b1 and y == y0 + s * (b - b0)]
        chi = sum(c * G ** (gamma * (b * (b - 1) // 2)) * TQ ** (b - b0) for (b, c) in on)
        need(chi.degree() == b1 - b0, "edge polynomial degree")
        for f, e in chi.factor():
            out.append(dict(gamma=int(gamma), f=f, deg=f.degree(), mult=int(e)))
    return out


def entries_key(ents):
    return sorted((e['gamma'], tuple(e['f'].list()), e['mult']) for e in ents)


def cert_entries(lst):
    out = []
    for e in lst:
        f = qpoly(e['factor'], QT)
        need(f.is_monic(), "edge factor not monic")
        out.append(dict(gamma=e['gamma'], f=f, deg=f.degree(), mult=e['mult']))
    return out


def match_entries(mine, cert_list, what):
    """Map certificate entry index -> my entry index (by (gamma, factor)); the multisets must agree."""
    ce = cert_entries(cert_list)
    need(entries_key(ce) == entries_key(mine), "%s (edge roots) differ from the recomputed ones" % what)
    pos = {(e['gamma'], tuple(e['f'].list())): i for i, e in enumerate(mine)}
    return [pos[(e['gamma'], tuple(e['f'].list()))] for e in ce]


def choices(ents, k):
    out = []

    def rec(i, rem, acc):
        if i == len(ents):
            if rem == 0:
                out.append(tuple(acc))
            return
        for t in range(ents[i]['mult'] + 1):
            if t * ents[i]['deg'] > rem:
                break
            rec(i + 1, rem - t * ents[i]['deg'], acc + [t])
    rec(0, k, [])
    return out


def choice_data(ents, t, g, at_inf):
    """(phi, gamma, slopes): phi = prod ((-1)^deg f f(0))^t * g^tau, tau = sum i*slope_(i), slopes sorted decreasing at
    0 and increasing at oo."""
    slopes = []; prod = QQ(1)
    for e, ti in zip(ents, t):
        slopes += [e['gamma']] * (ti * e['deg'])
        prod *= ((-1) ** e['deg'] * e['f'][0]) ** ti
    srt = sorted(slopes, reverse=not at_inf)
    tau = sum(i * s for i, s in enumerate(srt))
    return prod * QQ(g) ** tau, sum(slopes), srt


def translate(t_cert, cmap, nmine):
    t = [0] * nmine
    for ci, v in enumerate(t_cert):
        t[cmap[ci]] = v
    return tuple(t)


# ----------------------------------------------------------------------------------------------------------------------
# squeeze (format 5.3; B section 4, E section 2-3, P1 section 3.1)
# ----------------------------------------------------------------------------------------------------------------------
def char0_bound(P, g, k):
    e0 = edge_entries(P, g, False); eoo = edge_entries(P, g, True)
    ch0 = choices(e0, k); choo = choices(eoo, k)
    need(ch0 and choo, "no degree-%d choice at 0 or oo: then no order-%d right factor exists at all (not a squeeze)" % (k, k))
    d0 = [choice_data(e0, t, g, False) for t in ch0]
    doo = [choice_data(eoo, t, g, True) for t in choo]
    e0min, e0max = min(x[1] for x in d0), max(x[1] for x in d0)
    phi0min = min(abs(x[0]) for x in d0)
    phioomax = max(abs(x[0]) for x in doo)
    need(phi0min != 0, "zero edge root")
    pn, p0 = QX(P[-1]), QX(P[0])
    nrev = sum(c ** 2 for c in pn.list()); rlead = pn[pn.valuation()]
    np0 = sum(c ** 2 for c in p0.list()); plead = p0.leading_coefficient()
    Phi_sq = (phioomax / phi0min) ** 2 * (nrev / rlead ** 2) * (np0 / plead ** 2)
    return dict(e0=e0, eoo=eoo, e0_range=[int(e0min), int(e0max)], phi0_abs_min=phi0min, phioo_abs_max=phioomax,
                norm2_sq_rev_pn=nrev, rev_pn_lead=rlead, norm2_sq_p0=np0, p0_lead=plead, Phi_sq=Phi_sq,
                dp0=p0.degree() - p0.valuation())


def exponent_vectors(fac, k):
    out = []
    for t in itertools.product(*[range(e + 1) for _, e in fac]):
        if sum(ti * f.degree() for ti, (f, _) in zip(t, fac)) == k:
            out.append(t)
    return out


def right_division_remainder(P, g, p, cs):
    """Remainder of P mod p on right division by G = E^k + sum c_i E^i in F_p(x)[E; x -> g x]:
    u_0 = e_0, u_(j+1)[i] = sigma(u_j[i-1]) - sigma(u_j[k-1]) c_i; remainder sum_j p_j u_j."""
    k = len(cs); K = cs[0].parent()
    F = GF(p); gp = F(g)
    Rx = PolynomialRing(F, 'x')
    u = [K(1)] + [K(0)] * (k - 1)
    rem = [K(0)] * k
    for j in range(len(P)):
        pj = K(Rx(P[j]))
        if pj != 0:
            for i in range(k):
                if u[i] != 0:
                    rem[i] += pj * u[i]
        su = [sigma_frac(v, gp) if v != 0 else v for v in u]
        u = [(su[i - 1] if i > 0 else K(0)) - su[k - 1] * cs[i] for i in range(k)]
    return rem


def check_squeeze(P, g, k, rec):
    n = len(P) - 1
    c0rec = rec.get('char0') or {}; mp = rec.get('modp') or {}
    need(c0rec.get('k', k) == k, "char0.k differs")
    b = char0_bound(P, g, k)
    match_entries(b['e0'], c0rec.get('roots0', []), "roots0")
    match_entries(b['eoo'], c0rec.get('rootsoo', []), "rootsoo")
    ex = c0rec.get('exact') or {}
    for key in ('phi0_abs_min', 'phioo_abs_max', 'norm2_sq_rev_pn', 'rev_pn_lead', 'norm2_sq_p0', 'p0_lead', 'Phi_sq'):
        need(key in ex and rat(ex[key]) == b[key], "char0.exact.%s differs from the recomputed value" % key)
    need(c0rec.get('e0_range') == b['e0_range'], "e0_range %s != %s" % (c0rec.get('e0_range'), b['e0_range']))
    if 'deg_p0_minus_val_p0' in c0rec:
        need(c0rec['deg_p0_minus_val_p0'] == b['dp0'], "deg p0 - val p0 differs")
    # mod p
    p = mp.get('p')
    d = modp_hypotheses(P, g, p, mp.get('d'))
    F = GF(p); Fx = PolynomialRing(F, 'x'); K = Fx.fraction_field()
    rp = mp.get('rigid_point') or {}
    x0 = rp.get('x0'); need(is_int(x0) and 0 <= x0 < p, "rigid x0 not in F_p")
    pn = Fx(P[-1]); Delta = F(1); z = F(x0)
    for _ in range(d):
        Delta *= pn(z); z *= g
    need(Delta != 0, "Delta(x0) = 0 mod p")
    chi = phi0_at(P, g, p, d, x0).charpoly('T')
    need([int(c) for c in chi.list()] == rp.get('charpoly_low_to_high'), "rigid-point charpoly differs")
    fac = list(chi.factor())
    cfac = [(tuple(f['poly_low_to_high']), f['mult']) for f in rp.get('factors', [])]
    need(sorted(cfac) == sorted((tuple(int(c) for c in f.list()), e) for f, e in fac), "rigid-point factorisation differs")
    tv = exponent_vectors(fac, k)
    need(len(tv) == 1, "%d monic degree-%d divisors of chi(x0) (need exactly one)" % (len(tv), k))
    t = tv[0]
    need(all(ti in (0, e) for ti, (_, e) in zip(t, fac)), "the degree-%d divisor is not coprime to its cofactor" % k)
    if rp.get('divisor_exponents') is not None:
        pos = {(tuple(int(c) for c in f.list())): i for i, (f, _) in enumerate(fac)}
        mapped = [t[pos[tuple(f['poly_low_to_high'])]] for f in rp['factors']]
        need(mapped == rp['divisor_exponents'], "divisor_exponents differ")
    # the factor and the exact right division
    fc = mp.get('factor_c'); need(isinstance(fc, list) and len(fc) == k, "factor_c must have k entries")
    cs = []
    for c in fc:
        nu, de = fpoly(c['num'], p, Fx), fpoly(c['den'], p, Fx)
        need(de != 0 and de.is_monic(), "den not monic"); need(gcd(nu, de) == 1, "num, den not coprime")
        cs.append(K(nu) / K(de))
    rem = right_division_remainder(P, g, p, cs)
    need(all(v == 0 for v in rem), "E^k + sum c_i E^i does NOT right-divide P mod p")
    need(cs[0] != 0, "c_0 = 0 mod p")
    N = cs[0].numerator().degree()
    need(mp.get('deg_num_c0') == N, "deg_num_c0 %s != %d" % (mp.get('deg_num_c0'), N))
    e = N - max(b['e0_range'][1], 0) - b['dp0']
    need(e > 0, "e = N - max(e0max,0) - (deg p0 - val p0) = %d <= 0" % e)
    need(QQ(g) ** (2 * e) > b['Phi_sq'], "g^(2e) <= Phi^2: deg num c0 mod p = %d does not exceed the bound" % N)
    bound = max(b['e0_range'][1], 0) + b['dp0'] + float(RF(b['Phi_sq']).log() / (2 * RF(g).log()))
    return ("squeeze on order-%d operator, k=%d: unique mod-p factor (p=%d, d=%d, x0=%d, pattern %s) right-divides "
            "exactly, deg num c0 = %d > bound %.3f" % (n, k, p, d, x0, sorted(f.degree() for f, e in fac for _ in range(e)),
                                                       N, bound))


# ----------------------------------------------------------------------------------------------------------------------
# system route (format 5.4; C Theorem 7, Lemmas 3, 4, 8, 9, the tropical Lemma 6)
# ----------------------------------------------------------------------------------------------------------------------
def canonical(f, g):
    """(can, s): roots(f) = beta g^s for the roots beta of can; can monic with 1 <= |can(0)| < g^deg."""
    dg = f.degree(); c = abs(f[0]); G = QQ(g) ** dg
    need(c != 0, "orbit polynomial with root 0")
    s = 0
    while c >= G:
        c /= G; s += 1
    while c < 1:
        c *= G; s -= 1
    can = QX([cf * QQ(g) ** (s * i) for i, cf in enumerate(f.list())]) / QQ(g) ** (s * dg)
    need(can.is_monic() and 1 <= abs(can[0]) < G, "canonicalisation")
    return can, s


def point_poly(can, j, g):
    """monic can(x / g^j): roots beta g^j."""
    dg = can.degree()
    return QX([cf * QQ(g) ** (-j * i) for i, cf in enumerate(can.list())]) * QQ(g) ** (j * dg)


def ord_in(pi, f):
    f = QX(f); v = 0
    need(f != 0, "ord of 0")
    while True:
        qq, rr = f.quo_rem(pi)
        if rr != 0:
            return v
        f = qq; v += 1


def orbits_of(P, g):
    p0, pn = QX(P[0]), QX(P[-1])
    orbs = {}
    for tag, poly in (('p0', p0), ('pn', pn)):
        for f, e in poly.factor():
            if f == XQ:
                continue
            can, s = canonical(f, g)
            key = tuple(can.list())
            o = orbs.setdefault(key, dict(can=can, deg=can.degree(), p0={}, pn={}))
            o[tag][s] = o[tag].get(s, 0) + int(e)
    out = []
    for key in sorted(orbs, key=lambda t: (len(t), [str(c) for c in t])):
        o = orbs[key]
        js = sorted(set(o['p0']) | set(o['pn']))
        o['a'], o['b'] = js[0], js[-1]
        out.append(o)
    return out


def unimodular(P, g, o):
    """sum_j (ord_p0 - ord_pn) = 0 and every entry of N = prod_(i=w-1..0) (p_n C)(g^i x) has pi-adic valuation
    >= sum_(i<w) ord_pi p_n(g^i x), pi = point_poly(can, a); computed in Q[x]/(pi^s)."""
    if sum(o['p0'].values()) != sum(o['pn'].values()):
        return False
    n = len(P) - 1; a, b = o['a'], o['b']; w = b - a + 1
    pi = point_poly(o['can'], a, g)
    Ps = [[sigma(QX(f), QQ(g) ** i) for f in P] for i in range(w)]
    s = sum(ord_in(pi, Ps[i][n]) for i in range(w))
    if s == 0:
        return True
    mod = pi ** s
    Ps = [[f % mod for f in row] for row in Ps]
    # M = (p_n C)(x) then M <- (p_n C)(g^i x) M; (p_n C) M: rows j < n-1 are p_n * M[j+1], row n-1 is -sum_l p_l M[l]
    Mx = [[QX(0)] * n for _ in range(n)]
    for j in range(n - 1):
        Mx[j][j + 1] = Ps[0][n]
    for l in range(n):
        Mx[n - 1][l] = -Ps[0][l]
    for i in range(1, w):
        pr = Ps[i]
        new = [[(pr[n] * Mx[j + 1][c]) % mod for c in range(n)] for j in range(n - 1)]
        last = [QX(0)] * n
        for l in range(n):
            if pr[l] != 0:
                for c in range(n):
                    if Mx[l][c] != 0:
                        last[c] -= pr[l] * Mx[l][c]
        new.append([v % mod for v in last])
        Mx = new
    return all(Mx[i][c] % mod == 0 for i in range(n) for c in range(n))


def pole_bounds(o, gO):
    a, b = o['a'], o['b']
    dL = {a: 0}
    for j in range(a, b + 1):
        dL[j + 1] = dL[j] - o['pn'].get(j, 0)
    dR = {b + 1: 0}
    for j in range(b, a - 1, -1):
        dR[j] = dR[j + 1] - o['p0'].get(j, 0)
    return {j: max(0, -max(dL[j] - gO, dR[j])) for j in range(a + 1, b + 1)}


_TROP = {}


def trop_best(gammas, n, at_inf):
    key = (tuple(sorted(gammas)), n, at_inf)
    if key in _TROP:
        return _TROP[key]
    k = len(gammas)
    srt = sorted(gammas, reverse=not at_inf)
    N = [0]
    for i in range(k):
        N.append(N[-1] - srt[i])
    if at_inf:
        N = [-v for v in N]
    INF = None

    def tmin(a, b):
        return b if a is None else (a if b is None else min(a, b))
    rows = [[0 if l == i else INF for l in range(k)] for i in range(k)]
    for i in range(k, n):
        prev = rows[-1]
        rows.append([tmin(prev[l - 1] if l > 0 else INF,
                          None if prev[k - 1] is None else prev[k - 1] + N[l] - N[k]) for l in range(k)])
    best = {0: 0}
    for i in range(n):
        new = dict(best)
        for mask, v in best.items():
            for l in range(k):
                if not (mask >> l) & 1 and rows[i][l] is not None:
                    nm = mask | (1 << l); nv = v + rows[i][l]
                    if nm not in new or nv < new[nm]:
                        new[nm] = nv
        best = new
    res = best[(1 << k) - 1]
    _TROP[key] = res
    return res


def regenerate_classes(P, g, k):
    """The complete class list of Theorem 7 (format 5.4). Returns (orbits, e0, eoo, classes dict, counts)."""
    n = len(P) - 1
    orbs = orbits_of(P, g)
    for o in orbs:
        o['unimodular'] = unimodular(P, g, o)
        o['growth_range'] = [0, 0] if o['unimodular'] else [-sum(o['pn'].values()), sum(o['p0'].values())]
    e0 = edge_entries(P, g, False); eoo = edge_entries(P, g, True)
    ch0 = choices(e0, k); choo = choices(eoo, k)
    doo = {t: choice_data(eoo, t, g, True) for t in choo}
    classes = {}
    gvs = list(itertools.product(*[range(o['growth_range'][0], o['growth_range'][1] + 1) for o in orbs]))
    for gv in gvs:
        D = QX(1); Dpts = []
        for oi, (o, gO) in enumerate(zip(orbs, gv)):
            for j, Pj in sorted(pole_bounds(o, gO).items()):
                if Pj > 0:
                    D *= point_poly(o['can'], j, g) ** Pj; Dpts.append((oi, j, Pj))
        pis = [point_poly(o['can'], o['a'], g) for o in orbs]
        rho = QQ(1)
        for pi, gO in zip(pis, gv):
            rho *= (pi.leading_coefficient() / pi[0]) ** gO
        shift = sum(gO * o['deg'] for o, gO in zip(orbs, gv))
        for t0 in ch0:
            phi0, gamma0, s0 = choice_data(e0, t0, g, False)
            mu = -trop_best(s0, n, False)
            comp = []
            for too, (phioo, gammaoo, soo) in doo.items():
                if gammaoo != gamma0 + shift:
                    continue
                tt = rational_log(phioo / (phi0 * rho), g)
                if tt is None:
                    continue
                delta = -trop_best(soo, n, True)
                dd = D.degree() + mu + delta + tt
                if dd >= 0:
                    comp.append((too, tt, delta, dd))
            cpp = KX(phi0 * QQ(g) ** (-mu)) * KX(XQ) ** gamma0
            for pi, gO in zip(pis, gv):
                cpp *= KX(pi / pi[0]) ** gO
            classes[(gv, t0)] = dict(gamma0=gamma0, phi0=phi0, mu=mu, D=D, Dpts=Dpts, comp=comp,
                                     d=max(c[3] for c in comp) if comp else None, cpp=cpp)
    counts = dict(S0=len(ch0), Soo=len(choo), growth_vectors=len(gvs))
    return orbs, e0, eoo, classes, counts


def witness_rank(P, g, k, cls, wit, cp):
    """Rebuild M = sum_(j=0..d+1) e_j s_j (D(x_j)/D(x_0)) Lambda^k T_j over F_p and return (rank, m), after checking
    every hypothesis of Lemmas 8-9."""
    n = len(P) - 1
    p, x0, d = wit.get('p'), wit.get('x0'), wit.get('d')
    need(is_int(p) and is_prime(p), "witness p not prime"); need(p < 2 ** 31, "witness p >= 2^31 (checker limit)")
    need(g % p != 0, "witness: p | g")
    need(is_int(d) and d >= 0, "witness d")
    need(ord_mod(g, p) >= d + 2, "witness: ord_p(g) = %d < d + 2 = %d" % (ord_mod(g, p), d + 2))
    # x0 = 0 is allowed, as in the format: then M = e(Lambda^k C(0) / c''(0)), and a polynomial solution of degree <= d
    # with lowest coefficient w_s gives Lambda^k C(0) w_s = c''(0) g^s w_s (s <= d), so M is singular (indicial argument);
    # the hypotheses p_n(0), c''(0), D(0) != 0 below are exactly what that argument needs.
    need(is_int(x0) and 0 <= x0 < p, "witness x0 not in F_p")
    F = GF(p); Fx = PolynomialRing(F, 'x')
    num, den = cls['cpp'].numerator(), cls['cpp'].denominator()
    lc = den.leading_coefficient(); num, den = num / lc, den / lc
    D = cls['D']
    for poly, what in ((num, "num c''"), (den, "den c''"), (D, "D")):
        need(all(c.denominator() % p != 0 for c in poly.list()), "p divides a denominator of %s" % what)
    nump, denp, Dp = Fx(num), Fx(den), Fx(D)
    Pp = [Fx(f) for f in P]
    xs = [F(x0) * F(g) ** j for j in range(d + 2)]
    for j in range(d + 1):
        need(Pp[n](xs[j]) != 0, "p_n(x_%d) = 0" % j)
        need(nump(xs[j]) != 0 and denp(xs[j]) != 0, "c''(x_%d) not in F_p^x" % j)
    for j in range(d + 2):
        need(Dp(xs[j]) != 0, "D(x_%d) = 0" % j)
    Tt = PolynomialRing(F, 'T').gen()
    ep = 1
    for i in range(d + 1):
        ep *= (Tt - F(g) ** i)
    e = [int(c) for c in ep.list()]
    need(len(e) == d + 2, "e_j")
    m = cp.m
    Xm = np.eye(m, dtype=np.int64)
    s = F(1); D0inv = 1 / Dp(xs[0])
    Mm = (e[0] * np.eye(m, dtype=np.int64)) % p
    for j in range(d + 1):
        pv = [f(xs[j]) for f in Pp]
        cs = [int(-pv[l] / pv[n]) for l in range(n)]
        Xm = cp.apply_modp(cs, Xm, p)
        s = s * denp(xs[j]) / nump(xs[j])
        coef = int(F(e[j + 1]) * s * Dp(xs[j + 1]) * D0inv)
        if coef:
            Mm = (Mm + (coef * Xm) % p) % p
    return int(matrix(F, Mm.tolist()).rank()), m


def plucker_of_right_factor(Rop, n, g):
    """v_J = det(rows J) of the n x k matrix of E^i mod R (k = ord R), over Q(x)."""
    k = len(Rop) - 1
    rk = KX(Rop[k])
    rows = [[KX(1) if l == i else KX(0) for l in range(k)] for i in range(k)]
    while len(rows) < n:
        prev = rows[-1]
        sp = [sigma_frac(v, QQ(g)) if v != 0 else v for v in prev]
        rows.append([(sp[l - 1] if l > 0 else KX(0)) - sp[k - 1] * KX(Rop[l]) / rk for l in range(k)])
    return [matrix(KX, [rows[i] for i in J]).det() for J in itertools.combinations(range(n), k)]


def check_resolution(P, g, k, cls, res, dwit, Rop):
    need(Rop is not None and len(Rop) - 1 == k, "resolved class needs the cofactor R of order k = r - 1")
    n = len(P) - 1
    h = qpoly(res.get('h'))
    need(h != 0, "h = 0")
    vR = plucker_of_right_factor(Rop, n, g)
    w = [KX(h) * v for v in vR]
    for wJ in w:
        need(wJ.denominator() == 1, "w_J not a polynomial")
        need(wJ == 0 or wJ.numerator().degree() <= dwit, "deg w_J > d")
    cp = Compound(n, k)
    cs = [-KX(P[l]) / KX(P[n]) for l in range(n)]
    LkC = cp.dense(cs, KX(0), KX(1))
    D = KX(cls['D']); sD = KX(sigma(cls['D'], QQ(g)))
    for a in range(cp.m):
        lhs = cls['cpp'] * D * sigma_frac(w[a], QQ(g))
        rhs = sD * sum(LkC[a][b] * w[b] for b in range(cp.m) if LkC[a][b] != 0)
        need(lhs == rhs, "(*) fails for w = h v_R at row %d" % a)
    return max(v.numerator().degree() for v in w if v != 0)


def check_system(P, g, k, rec, operator, info):
    n = len(P) - 1
    orbs, e0, eoo, classes, counts = regenerate_classes(P, g, k)
    ld = rec.get('local_data') or {}
    # orbits: match by canonical polynomial
    corbs = ld.get('orbits') or []
    omap = []
    mykeys = {tuple(o['can'].list()): i for i, o in enumerate(orbs)}
    need(len(corbs) == len(orbs), "number of orbits %d != recomputed %d" % (len(corbs), len(orbs)))
    for co in corbs:
        key = tuple(qpoly(co['canonical']).list())
        need(key in mykeys, "orbit %s not found" % co['canonical'])
        o = orbs[mykeys[key]]
        omap.append(mykeys[key])
        need(co.get('window') == [o['a'], o['b']], "orbit window differs")
        pts = sorted([j, o['p0'].get(j, 0), o['pn'].get(j, 0)] for j in set(o['p0']) | set(o['pn']))
        cpts = sorted(x for x in co.get('points_j_ordp0_ordpn', []) if x[1] or x[2])
        need(cpts == pts, "orbit points (j, ord_p0, ord_pn) differ")
        need(co.get('unimodular') == o['unimodular'], "unimodularity flag differs (recomputed %s)" % o['unimodular'])
        need(co.get('growth_range') == o['growth_range'], "growth range differs")
    need(sorted(omap) == list(range(len(orbs))), "orbit list is not a bijection")
    m0 = match_entries(e0, ld.get('roots0', []), "roots0")
    moo = match_entries(eoo, ld.get('rootsoo', []), "rootsoo")
    c = rec.get('counts') or {}
    need(c == counts, "counts %s != recomputed %s" % (c, counts))
    cp = Compound(n, k)
    seen = set(); nwit = 0; nres = 0; nnone = 0; dmax = None
    for ccl in rec.get('classes') or []:
        gv_c = ccl.get('growth'); need(isinstance(gv_c, list) and len(gv_c) == len(orbs), "class growth vector")
        gv = [0] * len(orbs)
        for ci, v in enumerate(gv_c):
            gv[omap[ci]] = v
        key = (tuple(gv), translate(ccl.get('S0_multiplicities', []), m0, len(e0)))
        need(key in classes, "certificate class %s not in the regenerated list" % (key,))
        need(key not in seen, "class listed twice")
        seen.add(key)
        my = classes[key]
        need(ccl.get('gamma0') == my['gamma0'], "gamma0 differs")
        need(rat(ccl.get('phi0')) == my['phi0'], "phi0 differs")
        need(ccl.get('mu_tropical') == my['mu'], "mu_tropical %s != %s" % (ccl.get('mu_tropical'), my['mu']))
        need(ccl.get('degD') == my['D'].degree(), "degD differs")
        cD = sorted((omap[a], j, Pj) for a, j, Pj in ccl.get('D_points_orbit_j_P', []))
        need(cD == sorted(my['Dpts']), "D points differ")
        ccomp = sorted((translate(s['Soo'], moo, len(eoo)), s['t'], s['delta'], s['d']) for s in ccl.get('compatible_Soo', []))
        need(ccomp == sorted(my['comp']), "compatible S_oo list differs")
        need(ccl.get('d') == my['d'], "class d %s != %s" % (ccl.get('d'), my['d']))
        how = ccl.get('excluded_by')
        if my['d'] is None:
            nnone += 1
            continue
        dmax = my['d'] if dmax is None else max(dmax, my['d'])
        wit = ccl.get('witness'); need(isinstance(wit, dict), "class with compatible S_oo has no witness")
        need(is_int(wit.get('d')) and wit['d'] >= my['d'], "witness d below the class d")
        need(wit.get('m') == cp.m, "witness m differs")
        rk, m = witness_rank(P, g, k, my, wit, cp)
        need(wit.get('rank') == rk, "witness rank %s but rebuilt rank %d" % (wit.get('rank'), rk))
        if rk == m:
            nwit += 1
            continue
        need(how == 'resolved', "rank %d < m = %d and not resolved" % (rk, m))
        need(operator == 'Ahat_g' and info['cofactor_ok'], "resolved only for Ahat_g with a valid cofactor")
        need(k == info['r'] - 1, "resolved needs k = r - 1")
        need(rk == m - 1, "resolved needs rank m - 1, got %d" % rk)
        res = ccl.get('resolution') or {}
        need(res.get('factor') == 'R', "resolution factor must be R")
        wd = check_resolution(P, g, k, my, res, wit['d'], info['R'])
        nres += 1
    missing = [key for key in classes if key not in seen]
    need(not missing, "%d class(es) of the regenerated list are MISSING from the certificate, e.g. %s"
         % (len(missing), missing[0] if missing else None))
    return ("system on order-%d operator, k=%d: %d classes regenerated = certificate's (%d full-rank witnesses, %d "
            "resolved by R, %d with no compatible S_oo); max d %s" % (n, k, len(classes), nwit, nres, nnone, dmax))


# ----------------------------------------------------------------------------------------------------------------------
# a certificate
# ----------------------------------------------------------------------------------------------------------------------
def check_order(m, rec, info):
    need(isinstance(rec, dict), "no record")
    route = rec.get('route')
    need(route is not None, "open (route null): %s" % rec.get('notes', ''))
    if m == 0:
        need(route == 'order0', "order 0 must use route order0")
        need(info['order0_ok'], "order0 check failed (nonzero J_g past the tc window)")
        return "order0: tc window starts at %d, J_g[%d] != 0" % (info['order0_window'], info['order0_index'])
    op = rec.get('operator'); k = rec.get('k')
    if op == 'R':
        need(info['cofactor_ok'], "operator R needs a valid cofactor")
        need(m >= 2 and k == m - 1, "operator R needs m >= 2 and k = m - 1")
        P = info['R']
    elif op == 'Ahat_g':
        need(k == m, "operator Ahat_g needs k = m")
        P = info['A']
    else:
        raise CheckFail("unknown operator %r" % op)
    need(is_int(k) and 1 <= k <= len(P) - 2, "k out of range")
    g = info['g']
    if route == 'dcurv':
        return check_dcurv(P, g, k, rec)
    if route == 'squeeze':
        return check_squeeze(P, g, k, rec)
    if route == 'system':
        return check_system(P, g, k, rec, op, info)
    raise CheckFail("unknown route %r" % route)


def check_certificate(cert, verbose=True, orders_only=None):
    """`ok` requires every admissible order; `checked_orders_ok` may be partial.

    Both are conditional checks, not an all-index annihilation certificate.
    """
    t0 = time.time()
    out = dict(knot=cert.get('knot'), g=cert.get('g'), orders={}, common_ok=False,
               common_lines=[], ok=False, checked_orders_ok=False, coverage_complete=False,
               unchecked_orders=[], annihilation_verified=False,
               conditional_on=['all-index annihilation', 'actual sequence-value bindings'])
    try:
        need(cert.get('format') == 'mincert/1', "format is not mincert/1")
        need(cert.get('kind') == 'A', "kind is not A")
        u, meta, J = load_inputs(cert['knot'])
        info, lines = check_common(cert, u, meta, J)
        out['common_ok'] = True; out['common_lines'] = lines; out['admissible'] = info['admissible']
        out['unchecked_orders'] = list(info['admissible'])
        if orders_only is not None:
            need(bool(orders_only), "--orders must select at least one admissible order")
            need(all(is_int(m) for m in orders_only), "--orders must contain integers")
            need(len(set(orders_only)) == len(orders_only), "--orders contains duplicates")
            need(set(orders_only) <= set(info['admissible']), "--orders contains non-admissible orders")
    except CheckFail as e:
        out['common_lines'].append("FAIL: %s" % e)
        out['seconds'] = time.time() - t0
        return out
    orders = cert.get('orders') or {}
    for m in info['admissible']:
        if orders_only is not None and m not in orders_only:
            continue
        ts = time.time()
        try:
            txt = check_order(m, orders.get(str(m)), info)
            out['orders'][m] = (True, txt, time.time() - ts)
        except CheckFail as e:
            out['orders'][m] = (False, str(e), time.time() - ts)
        if verbose:
            ok, txt, sec = out['orders'][m]
            print("    m=%-2d %s  %s  (%.1f s)" % (m, 'PASS' if ok else 'FAIL', txt, sec), flush=True)
    out['unchecked_orders'] = sorted(set(info['admissible']) - set(out['orders']))
    out['coverage_complete'] = not out['unchecked_orders']
    out['checked_orders_ok'] = all(v[0] for v in out['orders'].values())
    out['ok'] = out['checked_orders_ok'] and out['coverage_complete']
    out['claims_minimal'] = (cert.get('open_orders') == [] and str(cert.get('status', '')).startswith('MINIMAL'))
    out['seconds'] = time.time() - t0
    return out


def verdict_text(res):
    if res['ok']:
        return ("MINIMAL at q=%s, conditional on all-index annihilation and actual sequence-value bindings"
                % res['g'])
    if res['checked_orders_ok']:
        return "PARTIAL order exclusions passed; unchecked orders %s" % res['unchecked_orders']
    return "NOT CONFIRMED"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('files', nargs='*')
    ap.add_argument('--json', help='write the verdicts here')
    ap.add_argument('--orders', help='comma-separated orders to check (debugging)')
    a = ap.parse_args()
    os.chdir(ROOT)
    selftest_compound()
    files = a.files or ['out/mincert/%s_g%d.json' % (k, g) for k in DEFAULT_KNOTS for g in (2, 3)]
    only = None
    if a.orders is not None:
        try:
            only = [int(x) for x in a.orders.split(',')]
        except ValueError:
            ap.error('--orders must be a nonempty comma-separated list of integers')
    results = []; bad = 0
    for f in files:
        cert = json.load(open(f))
        print("%s  (%s, g=%s)" % (f, cert.get('knot'), cert.get('g')), flush=True)
        res = check_certificate(cert, orders_only=only)
        for line in res['common_lines']:
            print("    common: %s" % line)
        verdict = verdict_text(res)
        if res['ok'] and not res.get('claims_minimal'):
            verdict += " (but the certificate does not claim MINIMAL)"
        print("  => %s  [%.1f s]" % (verdict, res['seconds']), flush=True)
        bad += 0 if res['checked_orders_ok'] else 1
        results.append(dict(file=f, knot=res['knot'], g=res['g'], ok=res['ok'], common_ok=res['common_ok'],
                            checked_orders_ok=res['checked_orders_ok'], coverage_complete=res['coverage_complete'],
                            unchecked_orders=res['unchecked_orders'], annihilation_verified=res['annihilation_verified'],
                            conditional_on=res['conditional_on'],
                            common=res['common_lines'], seconds=res['seconds'],
                            orders={str(m): dict(ok=v[0], text=v[1], seconds=v[2]) for m, v in res['orders'].items()}))
    if a.json:
        json.dump(results, open(a.json, 'w'), indent=1)
    print("%d of %d requested checks passed; %d complete order exclusions (conditional on annihilation)"
          % (len(files) - bad, len(files), sum(res['ok'] for res in results)))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
