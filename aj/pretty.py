"""Pretty-printing q-holonomic operators in Garoufalidis' E, Q notation.

    sage -python aj/pretty.py 3_1                        # Ahat and rec_C of 3_1, unicode, factored
    sage -python aj/pretty.py 5_2 --kind A --style latex
    sage -python aj/pretty.py 4_1 --kind A --q1 --ML     # eps(Ahat) in M, L, factored over Z[M, L] (Sage)
    sage -python aj/pretty.py 8_5 --kind A --max-core 40 # big operator: factor structure, long cores abbreviated
    python3 aj/pretty.py 3_1                             # plain Python works too (no whole-core factoring)

    from pretty import pretty, parse, load
    u, kind = load('3_1', 'A'); print(pretty(u, kind))

CONVENTIONS (see aj/qhsolve.py and aj/qholo.py).  An operator is stored as {(b, j, e): c}, the monomial c q^e x^j E^b
with x to the left of E, acting on a sequence s(k) by (E s)(k) = s(k+1), (x s)(k) = q^k s(k).  Garoufalidis writes
operators as sum_b a_b(Q, q) E^b with (E f)(n) = f(n+1), (Q f)(n) = q^n f(n), EQ = qQE, and they are printed that way:

    Ahat (kind 'A'): s(k) = J(k+1) (J(1) = 1), so x = q^(N-1) = q^-1 Q on f(N) = J(N):  c q^e x^j  ->  c q^(e-j) Q^j
    rec_C (kind 'C'): s(k) = C(k), the Habiro coefficients, and x = q^k = Q exactly:     c q^e x^j  ->  c q^e Q^j

Q always follows the indexing set: (Q F)(N) = q^N F(N), including (Q C)(k) = q^k C(k).
The symbol x is an internal coefficient coordinate, not a different Habiro operator.

convention='x' prints the stored form instead (variable x, no shift).  q = 1 (q1=True): the classical limit, with
E -> L and Q -> M^2 (vars='ML'), the specialisation aj/check_aj.py tests AJ on; `orient` applies its L -> 1/L, M -> 1/M
reflections (b -> bmax - b, j -> jmax - j).

EACH E-COEFFICIENT a_b(Q, q) is written as  sign * content * q^a Q^b * (cyclotomic factors) * (other factors) * core:
  - cyclotomic factors are the factors Phi_n(q^a Q^b) (a monomial m = q^a Q^b with gcd(a, b) = 1), found exactly and in
    plain Python: such a factor is a Minkowski summand of the Newton polygon, so its direction (a, b) is an edge
    direction, and in coordinates m, m' (a unimodular completion) it divides every m'-slice of a_b as a univariate
    polynomial in m.  They are merged into Garoufalidis-style binomials, (1 - m^k) = -prod_{d | k} Phi_d(m) and
    (1 + m^k) = prod_{d | 2k, d not | k} Phi_d(m); what does not merge prints as Phi_n(m).
  - other factors: Sage's factorisation over Z[q, Q] of what is left (factor='full', or 'auto' when Sage is importable
    and the rest has at most `full_max` terms).  factor='binomial' stops at the cyclotomic factors, 'none' factors
    nothing but the monomial.
  - the core: what is left, printed as a polynomial in Q whose coefficients (Laurent polynomials in q) are written
    q^i (1 + ...) -- or, with max_core, abbreviated to its size when it has more terms than that.

Every printed form is checked: the factored coefficient is multiplied back and compared with the stored one
(check=True), and `parse` reads any of the three styles back into an operator (aj/test_pretty.py round-trips every
stored operator through it).
"""
import os, sys, re, json, math
from functools import lru_cache

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, '..'))


# ----------------------------------------------------------------------------------------------------------------------
# loading
# ----------------------------------------------------------------------------------------------------------------------
def load(knot, kind='A', source='json'):
    """(u, kind) for a stored operator: u = {(b, j, e): c} in the stored x-convention.  source 'json' reads
    out/qholo/<knot>_{ahat,recC}.json (falling back to the store), 'store' reads out/jonesrec_ops.sqlite."""
    kind = {'ahat': 'A', 'a': 'A', 'recc': 'C', 'c': 'C'}.get(kind.lower(), kind)
    path = os.path.join(ROOT, 'out', 'qholo', '%s_%s.json' % (knot, 'ahat' if kind == 'A' else 'recC'))
    if source == 'json' and os.path.exists(path): return from_json(json.load(open(path))), kind
    sys.path.insert(0, HERE)
    from opstore import OpStore
    u, meta = OpStore().best(knot, kind)
    if u is None: raise LookupError("no %s operator stored for %s" % (kind, knot))
    return u, kind

def from_json(d):
    """The operator of an out/qholo JSON record (Ahat keeps it under 'coefficients', rec_C under 'cells')."""
    rows = d['coefficients'] if 'coefficients' in d else d['cells']
    return {(int(b), int(j), int(e)): int(c) for b, j, e, c in rows}

def to_Q(u, kind):
    """{(b, j, i): c} for c q^i Q^j E^b in Garoufalidis' Q (Ahat: x = q^-1 Q)."""
    s = 1 if kind == 'A' else 0
    return {(b, j, e - s * j): c for (b, j, e), c in u.items()}

def from_Q(v, kind):
    s = 1 if kind == 'A' else 0
    return {(b, j, i + s * j): c for (b, j, i), c in v.items()}

def eps(u, orient=(1, 1)):
    """The q = 1 specialisation {(b, j): c} (sum over the q-exponents), optionally reflected as aj/check_aj.py does."""
    out = {}
    for (b, j, _), c in u.items(): out[(b, j)] = out.get((b, j), 0) + c
    out = {k: c for k, c in out.items() if c}
    if orient != (1, 1) and out:
        bmax = max(b for b, _ in out); jmax = max(j for _, j in out)
        out = {(bmax - b if orient[0] < 0 else b, jmax - j if orient[1] < 0 else j): c for (b, j), c in out.items()}
    return out


# ----------------------------------------------------------------------------------------------------------------------
# bivariate Laurent polynomials {(i, j): c} (i the q-exponent, j the Q-exponent) and univariate helpers
# ----------------------------------------------------------------------------------------------------------------------
def pmul(f, g):
    out = {}
    for (a1, b1), c1 in f.items():
        for (a2, b2), c2 in g.items():
            k = (a1 + a2, b1 + b2); out[k] = out.get(k, 0) + c1 * c2
    return {k: c for k, c in out.items() if c}

def ppow(f, n):
    out = {(0, 0): 1}
    for _ in range(n): out = pmul(out, f)
    return out

def pshift(f, di, dj, s=1): return {(i + di, j + dj): s * c for (i, j), c in f.items()}

def udiv(num, den):
    """Exact division of integer coefficient lists (low -> high) by a monic den; (quotient, remainder is zero)."""
    num = list(num); n, m = len(num) - 1, len(den) - 1
    if n < m: return None, any(num) is False
    q = [0] * (n - m + 1)
    for k in range(n - m, -1, -1):
        c = num[k + m]
        if c:
            q[k] = c
            for t in range(m + 1): num[k + t] -= c * den[t]
    return q, not any(num[:m])

@lru_cache(maxsize=None)
def cyclotomic(n):
    """Phi_n as a tuple of integer coefficients, low -> high."""
    p = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d == 0: p, ok = udiv(p, cyclotomic(d)); assert ok
    return tuple(p)

@lru_cache(maxsize=None)
def _phi_upto(B):
    phi = list(range(B + 1))
    for p in range(2, B + 1):
        if phi[p] == p:
            for k in range(p, B + 1, p): phi[k] -= phi[k] // p
    return phi

def _is_prime(n):
    if n < 2: return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0: return n == p
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def _prime_factors(n):
    out, p = set(), 2
    while p * p <= n:
        while n % p == 0: out.add(p); n //= p
        p += 1
    if n > 1: out.add(n)
    return out

@lru_cache(maxsize=None)
def _root_of_unity(n, which=0):
    """(p, zeta): a prime p = 1 mod n near 2^31 and a primitive n-th root of unity mod p (`which` picks another prime)."""
    k = (1 << 31) // n + 1 + 7919 * which
    while not _is_prime(k * n + 1): k += 1
    p = k * n + 1; rs = _prime_factors(n)
    for g in range(2, p):
        z = pow(g, (p - 1) // n, p)
        if all(pow(z, n // r, p) != 1 for r in rs): return p, z

def cyclotomic_divisors(g):
    """The n with Phi_n | g for an integer coefficient list g (g[0] != 0): a modular filter, then exact division."""
    L = len(g) - 1
    if L < 1: return []
    phi = _phi_upto(7 * L + 30); out = []
    ns = [n for n in range(1, 7 * L + 31) if phi[n] <= L]
    try:                                   # a float filter over all n at once: a true root of unity root evaluates to
        import numpy as np                 # about L * 1e-16 * sum|c| / max|c|, far below the threshold, so nothing is lost;
        big = max(abs(c) for c in g)       # what passes is still decided exactly below
        cf = np.array([c / big for c in reversed(g)], dtype=float)
        z = np.exp(2j * np.pi / np.array(ns, dtype=float))
        v = np.zeros(len(ns), dtype=complex)
        for c in cf: v = v * z + c
        ns = [n for n, x in zip(ns, np.abs(v)) if x <= 1e-6 * (np.abs(cf).sum())]
    except ImportError: pass
    for n in ns:
        if n <= 2: hit = sum(c * (1 if n == 1 else (-1) ** k) for k, c in enumerate(g)) == 0
        else:
            hit = True
            for which in (0, 1):
                p, z = _root_of_unity(n, which); v = 0
                for c in reversed(g): v = (v * z + c) % p
                if v: hit = False; break
        if hit and udiv(g, cyclotomic(n))[1]: out.append(n)
    return out

def hull_directions(pts):
    """Primitive edge directions (a, b), b > 0 or (b == 0, a > 0), of the convex hull of the exponent points."""
    P = sorted(set(pts))
    if len(P) < 2: return []
    def cross(o, a, b): return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    lo, hi = [], []
    for p in P:
        while len(lo) >= 2 and cross(lo[-2], lo[-1], p) <= 0: lo.pop()
        lo.append(p)
    for p in reversed(P):
        while len(hi) >= 2 and cross(hi[-2], hi[-1], p) <= 0: hi.pop()
        hi.append(p)
    H = lo[:-1] + hi[:-1]
    dirs = set()
    for k in range(len(H)):
        (x0, y0), (x1, y1) = H[k], H[(k + 1) % len(H)]
        dx, dy = x1 - x0, y1 - y0; g = math.gcd(dx, dy)
        if g == 0: continue
        dx, dy = dx // g, dy // g
        if dy < 0 or (dy == 0 and dx < 0): dx, dy = -dx, -dy
        dirs.add((dx, dy))
    return sorted(dirs, key=lambda d: (d[1], abs(d[0]), d[0]))

def _completion(a, b):
    """(c, d) with a d - b c = 1."""
    def eg(x, y):
        if y == 0: return (x, 1, 0)
        g, s, t = eg(y, x % y); return (g, t, s - (x // y) * t)
    g, x, y = eg(a, b)                       # a x + b y = g = +-1
    x, y = x * g, y * g
    return -y, x

def _slices(f, a, b):
    """f in coordinates m = q^a Q^b, m' = q^c Q^d: {l: {k: coeff}} and (c, d)."""
    c, d = _completion(a, b); S = {}
    for (i, j), v in f.items(): S.setdefault(-b * i + a * j, {})[d * i - c * j] = v
    return S, (c, d)

def _try_divide(f, a, b, n):
    """f / Phi_n(q^a Q^b) when it divides exactly, else None."""
    S, (c, d) = _slices(f, a, b); den = cyclotomic(n); out = {}
    for l, sl in S.items():
        k0 = min(sl); g = [0] * (max(sl) - k0 + 1)
        for k, v in sl.items(): g[k - k0] = v
        qt, ok = udiv(g, den)
        if not ok or qt is None: return None
        for t, v in enumerate(qt):
            if v: k = k0 + t; out[(k * a + l * c, k * b + l * d)] = v
    return out

def strip_cyclotomic(f):
    """(cyc, rest): cyc = {((a, b), n): multiplicity}, f = prod Phi_n(q^a Q^b)^mult * rest, over every monomial."""
    cyc = {}
    while True:
        found = False
        for (a, b) in hull_directions(list(f)):
            S, _ = _slices(f, a, b)
            if any(len(sl) == 1 for sl in S.values()): continue
            sl = min(S.values(), key=lambda s: max(s) - min(s)); k0 = min(sl)
            g = [0] * (max(sl) - k0 + 1)
            for k, v in sl.items(): g[k - k0] = v
            for n in cyclotomic_divisors(g):
                while True:
                    h = _try_divide(f, a, b, n)
                    if h is None: break
                    f = h; cyc[((a, b), n)] = cyc.get(((a, b), n), 0) + 1; found = True
            if found: break                  # the polygon changed: recompute its edges
        if not found: return cyc, f


# ----------------------------------------------------------------------------------------------------------------------
# one coefficient, factored
# ----------------------------------------------------------------------------------------------------------------------
def sage_available():
    import importlib.util
    return importlib.util.find_spec('sage') is not None

def _sage_factor(f):
    """[(factor dict, multiplicity)], unit for f with nonnegative exponents, over Z[q, Q]."""
    from sage.all import ZZ, PolynomialRing
    R = PolynomialRing(ZZ, 'q,Q'); F = R(dict(f)).factor()
    return [({tuple(int(x) for x in k): int(v) for k, v in p.dict().items()}, int(e)) for p, e in F], int(F.unit())

def _normal(f):
    """(sign, (di, dj), g) with f = sign * q^di Q^dj * g, g's exponents >= 0 with minimum 0, and g's term of lowest
    (Q, q)-degree positive."""
    di = min(i for i, _ in f); dj = min(j for _, j in f)
    g = {(i - di, j - dj): c for (i, j), c in f.items()}
    s = 1 if g[min(g, key=lambda t: (t[1], t[0]))] > 0 else -1
    return s, (di, dj), {k: s * c for k, c in g.items()}

class Factored:
    """a_b = sign * content * q^mono[0] Q^mono[1] * prod(Phi_n(m)^e) * prod(other^e) * core."""
    def __init__(self, f, mode='auto', full_max=4000):
        g = 0
        for c in f.values(): g = math.gcd(g, c)
        s, sh, h = _normal(f)
        self.sign, self.content, self.mono = s, g, sh
        h = {k: c // g for k, c in h.items()}
        self.cyc, self.others = {}, []
        if mode != 'none' and len(h) > 1: self.cyc, h = strip_cyclotomic(h)
        s2, sh2, h = _normal(h)                      # cyclotomic division leaves a Laurent rest
        self.sign *= s2; self.mono = (self.mono[0] + sh2[0], self.mono[1] + sh2[1])
        if len(h) > 1 and (mode == 'full' or (mode == 'auto' and len(h) <= full_max and sage_available())):
            facs, unit = _sage_factor(h); self.sign *= unit; rest = {(0, 0): 1}
            for p, e in facs:
                if len(p) == 1:                      # a monomial Sage split off (should not happen after _normal)
                    (k, c), = p.items(); rest = pmul(rest, {k: c ** e})
                    continue
                sp, shp, p = _normal(p)
                self.sign *= sp ** e; self.mono = (self.mono[0] + e * shp[0], self.mono[1] + e * shp[1])
                self.others.append((p, e))
            (k, c), = rest.items(); assert abs(c) == 1
            self.sign *= c; self.mono = (self.mono[0] + k[0], self.mono[1] + k[1]); h = {(0, 0): 1}
        self.others.sort(key=lambda pe: (max(j for _, j in pe[0]), len(pe[0])))
        self.core = h

    def expand(self):
        # from the core outwards, one small factor at a time: linear in the size of the result
        f = pshift(self.core, self.mono[0], self.mono[1], self.sign * self.content)
        for ((a, b), n), e in self.cyc.items():
            ph = {(k * a, k * b): v for k, v in enumerate(cyclotomic(n)) if v}
            for _ in range(e): f = pmul(f, ph)
        for p, e in self.others:
            for _ in range(e): f = pmul(f, p)
        return f

    def groups(self):
        """The cyclotomic factors merged per base monomial: [(kind, (a, b), k_or_n, multiplicity)] with kind '-' for
        (1 - m^k), '+' for (1 + m^k), 'Phi' for a lone Phi_n(m)."""
        by = {}
        for (ab, n), e in self.cyc.items(): by.setdefault(ab, {})[n] = e
        out = []
        for ab, ms in by.items():
            ms = dict(ms); got = {}
            def take(ds):
                for d in ds: ms[d] -= 1
                for d in ds:
                    if not ms[d]: del ms[d]
            while ms:
                done = False
                for k in sorted({n for n in ms}, reverse=True):          # (1 - m^k): every divisor of k present
                    ds = [d for d in range(1, k + 1) if k % d == 0]
                    if all(d in ms for d in ds): take(ds); got[('-', k)] = got.get(('-', k), 0) + 1; done = True; break
                if done: continue
                for k in sorted({n // 2 for n in ms if n % 2 == 0}, reverse=True):   # (1 + m^k)
                    ds = [d for d in range(1, 2 * k + 1) if (2 * k) % d == 0 and k % d != 0]
                    if all(d in ms for d in ds): take(ds); got[('+', k)] = got.get(('+', k), 0) + 1; done = True; break
                if done: continue
                n = min(ms); take([n]); got[('Phi', n)] = got.get(('Phi', n), 0) + 1
            for (kd, k), e in got.items(): out.append((kd, ab, k, e))
        def deg(t):                                    # the printed factor's (Q-degree, q-degree)
            kd, (a, b), k, _ = t; d = k if kd != 'Phi' else _phi_upto(k)[k]
            return (d * b, d * a, {'-': 0, '+': 1, 'Phi': 2}[kd], k)
        out.sort(key=deg)
        return out


# ----------------------------------------------------------------------------------------------------------------------
# styles and rendering
# ----------------------------------------------------------------------------------------------------------------------
SUP = str.maketrans('-0123456789', '⁻⁰¹²³⁴⁵⁶⁷⁸⁹'); SUB = str.maketrans('0123456789', '₀₁₂₃₄₅₆₇₈₉')

class Style:
    def __init__(self, style):
        self.name = {'EQ': 'unicode', 'QE': 'unicode', 'ML': 'unicode'}.get(style, style)
        if self.name not in ('unicode', 'ascii', 'latex'): raise ValueError("style is unicode (EQ), ascii or latex")
        self.mul = '*' if self.name == 'ascii' else ''
    def pow(self, e):
        if e == 1: return ''
        return {'ascii': '^%d' % e, 'unicode': str(e).translate(SUP), 'latex': '^{%d}' % e}[self.name]
    def phi(self, n, arg):
        if self.name == 'unicode': return 'Φ%s(%s)' % (str(n).translate(SUB), arg)
        return ('Phi_%d(%s)' if self.name == 'ascii' else r'\Phi_{%d}(%s)') % (n, arg)
    def paren(self, s, e=1): return '(' + s + ')' + self.pow(e)

def _mono(st, c, exps, names):
    """c >= 1 times the monomial with these exponents; names = [(name, multiplier)]."""
    parts = [nm + st.pow(e * mult) for (nm, mult), e in zip(names, exps) if e]
    if not parts: return str(c)
    s = st.mul.join(parts)
    return s if c == 1 else str(c) + st.mul + s

def _join(pieces):
    """[(sign, body)] -> 'a - b + c'."""
    out = ''
    for k, (s, body) in enumerate(pieces):
        out += ('-' if s < 0 else '') + body if k == 0 else (' - ' if s < 0 else ' + ') + body
    return out

def _flat(st, f, names):
    """A polynomial as a flat sum, ascending in the last variable, then the first."""
    return _join([(1 if c > 0 else -1, _mono(st, abs(c), k, names)) for k, c in sorted(f.items(), key=lambda t: (t[0][1], t[0][0]))])

def _grouped(st, f, names, max_core=None):
    """[(sign, body)]: f as a polynomial in the second variable, each coefficient q^i (1 + ...) when it has several
    terms.  With max_core and more terms than that: one piece naming the size."""
    if max_core is not None and len(f) > max_core:
        js = [j for _, j in f]; is_ = [i for i, _ in f]
        return [(1, '[%d terms, %s-degree %d..%d, q-exponents %d..%d]' % (len(f), names[1][0], min(js) * names[1][1],
                                                                        max(js) * names[1][1], min(is_), max(is_)))]
    by = {}
    for (i, j), c in f.items(): by.setdefault(j, {})[i] = c
    pieces = []
    for j in sorted(by):
        sl = by[j]
        if len(sl) == 1:
            (i, c), = sl.items(); pieces.append((1 if c > 0 else -1, _mono(st, abs(c), (i, j), names))); continue
        i0 = min(sl); s = 1 if sl[i0] > 0 else -1
        if j == 0 and i0 == 0 and not pieces:            # the constant slice leads: no parentheses needed
            pieces += [(1 if c > 0 else -1, _mono(st, abs(c), (i, 0), names)) for i, c in sorted(sl.items())]; continue
        inner = _join([(1 if s * c > 0 else -1, _mono(st, abs(c), (i - i0, 0), names)) for i, c in sorted(sl.items())])
        parts = ([_mono(st, 1, (i0, 0), names)] if i0 else []) + ['(' + inner + ')'] + ([_mono(st, 1, (0, j), names)] if j else [])
        pieces.append((s, st.mul.join(parts)))
    return pieces

def _binomial(kd, a, b, k):
    return {(0, 0): 1, (k * a, k * b): -1 if kd == '-' else 1}

def render_coeff(st, F, names, max_core=None):
    """(sign, body) for one Factored coefficient; body '1' when it is +-1.  Every sum in body is parenthesised."""
    sign = F.sign; mono = list(F.mono); facs = []
    for kd, (a, b), k, e in F.groups():
        if kd == '-': sign *= (-1) ** e                     # 1 - m^k = -prod_{d | k} Phi_d(m)
        if kd == 'Phi' and a >= 0:
            facs.append(st.phi(k, _mono(st, 1, (a, b), names)) + st.pow(e)); continue
        g = _binomial(kd, a, b, k) if kd != 'Phi' else {(t * a, t * b): v for t, v in enumerate(cyclotomic(k)) if v}
        s, (di, dj), g = _normal(g)
        sign *= s ** e; mono[0] += e * di; mono[1] += e * dj
        facs.append(st.paren(_flat(st, g, names), e))
    for p, e in F.others: facs.append(st.paren(_join(_grouped(st, p, names, max_core)), e))
    if len(F.core) > 1:
        pcs = _grouped(st, F.core, names, max_core)
        facs.append(st.paren(_join(pcs)) if len(pcs) > 1 else pcs[0][1])
    head = _mono(st, F.content, tuple(mono), names) if (F.content != 1 or any(mono) or not facs) else ''
    return sign, st.mul.join(([head] if head else []) + facs)

def _outer(st, name, b):
    return '' if b == 0 else name + st.pow(b)

def op_pieces(st, coeffs, names, outer='E', mode='auto', max_core=None, full_max=4000, check=True):
    """coeffs {b: {(i, j): c}} -> [(sign, body)], E-powers descending."""
    pieces = []
    for b in sorted(coeffs, reverse=True):
        f = coeffs[b]
        if not f: continue
        F = Factored(f, mode, full_max)
        if check: assert F.expand() == f, "factored coefficient of E^%d does not expand back" % b
        s, body = render_coeff(st, F, names, max_core)
        Ep = _outer(st, outer, b)
        if body == '1': body = Ep or '1'
        elif Ep: body = body + st.mul + Ep
        pieces.append((s, body))
    return pieces

def render_op(st, coeffs, names, outer='E', mode='auto', max_core=None, full_max=4000, lines=True, check=True):
    pieces = op_pieces(st, coeffs, names, outer, mode, max_core, full_max, check)
    if not pieces: return '0'
    if not lines or len(pieces) == 1: return _join(pieces)
    if st.name == 'latex':
        rows = ['&' + ('-' if s < 0 else '') + body if k == 0 else '&' + ('- ' if s < 0 else '+ ') + body for k, (s, body) in enumerate(pieces)]
        return '\\begin{aligned}\n' + ' \\\\\n'.join(rows) + '\n\\end{aligned}'
    return '\n'.join(('   ' + ('-' if s < 0 else ' ') + body) if k == 0 else '  ' + ('- ' if s < 0 else '+ ') + body
                     for k, (s, body) in enumerate(pieces))


# ----------------------------------------------------------------------------------------------------------------------
# the entry points
# ----------------------------------------------------------------------------------------------------------------------
def _title(st, kind, knot, q1):
    base = {'A': {'unicode': 'Â', 'ascii': 'Ahat', 'latex': r'\hat{A}'}, 'C': {'unicode': 'Ĉ', 'ascii': 'recC', 'latex': r'\hat{C}'}}[kind][st.name]
    if knot: base += {'unicode': '(%s)' % knot, 'ascii': '(%s)' % knot, 'latex': '_{%s}' % knot.replace('_', r'\_')}[st.name]
    if q1: base = {'unicode': 'ε(%s)', 'ascii': 'eps(%s)', 'latex': r'\varepsilon(%s)'}[st.name] % base
    return base

def normalise(u, kind):
    """(u', unit): u' = unit * u with unit = +-q^s making the top E-coefficient's monomial prefactor 1 (the gauge the
    printer uses with normalise=True; the annihilator is determined up to such a unit)."""
    v = to_Q(u, kind); bmax = max(b for b, _, _ in v)
    F = Factored({(i, j): c for (b, j, i), c in v.items() if b == bmax}, 'none')
    s, t = F.sign, -F.mono[0]
    return {(b, j, e + t): s * c for (b, j, e), c in u.items()}, (s, t)

def pretty(u, kind='A', style='EQ', knot=None, q1=False, vars='QE', orient=(1, 1), factor='auto', convention='Q',
           max_core=None, full_max=4000, lines=True, check=True, title=True, whole=None, norm=False):
    """The operator u = {(b, j, e): c} (stored x-convention) printed as sum_b a_b(Q, q) E^b.

    style      'EQ' / 'unicode' (default), 'ascii' (pasteable into Sage with E, Q commuting symbols), 'latex'
    kind       'A' (Ahat: Q = q x) or 'C' (rec_C: Q = x)
    q1         print the q = 1 specialisation; vars='ML' writes it in M, L (Q -> M^2, E -> L); orient as check_aj
    whole      (q1 only) factor eps over Z[Q, E] as a whole with Sage -- the AJ view (L - 1) A_K(M, L) (M-only);
               default: when Sage is importable
    factor     'auto' | 'full' | 'binomial' | 'none', see the module docstring
    convention 'Q' (Garoufalidis) or 'x' (the stored form, x = q^(N-1) for Ahat)
    max_core   abbreviate cores with more terms than this (the printout is then not parseable)
    norm       print +-q^s * u instead, the gauge in which the top coefficient has monomial prefactor 1; the unit is
               stated in a leading comment line
    """
    st = Style(style); pre = ''
    if norm:
        u, (s, t) = normalise(u, kind)
        pre = {'latex': '% ', 'unicode': '# ', 'ascii': '# '}[st.name] + 'normalised: this is %s%s times the stored operator\n' % (
            '-' if s < 0 else '', 'q^%d' % t if t else '1')
    head = (_title(st, kind, knot, q1) + ' =') if title else ''
    if q1:
        ep = eps(u, orient)
        names = [('q', 1), ('M', 2)] if vars == 'ML' else [('q', 1), ('Q', 1)]
        outer = 'L' if vars == 'ML' else 'E'
        if whole is None: whole = sage_available() and factor != 'none'
        if whole: body = _whole_eps(st, ep, names, outer, factor, check)
        else:
            coeffs = {}
            for (b, j), c in ep.items(): coeffs.setdefault(b, {})[(0, j)] = c
            body = render_op(st, coeffs, names, outer, factor, max_core, full_max, lines, check)
    else:
        if convention == 'x': v = {(b, j, e): c for (b, j, e), c in u.items()}; names = [('q', 1), ('x', 1)]
        else: v = to_Q(u, kind); names = [('q', 1), ('Q', 1)]
        coeffs = {}
        for (b, j, i), c in v.items(): coeffs.setdefault(b, {})[(i, j)] = c
        body = render_op(st, coeffs, names, 'E', factor, max_core, full_max, lines, check)
    if title: body = ('\n' if '\n' in body else ' ') + body
    return pre + head + body

def _whole_eps(st, ep, names, outer, factor, check):
    """eps factored over Z[Q, E] (Sage), each factor written as a polynomial in E (L) with factored coefficients:
    the E-dependent factors first, then the Q-only (M-only) ones."""
    from sage.all import ZZ, PolynomialRing
    R = PolynomialRing(ZZ, 'Q,E'); Fz = R({(j, b): c for (b, j), c in ep.items()}).factor()
    sign = int(Fz.unit()); facs = [({(int(k[1]), int(k[0])): int(c) for k, c in R(p).dict().items()}, int(e)) for p, e in Fz]
    if check:
        tot = {(0, 0): sign}
        for d, e in facs: tot = pmul(tot, ppow(d, e))
        assert tot == ep, "the factorisation of eps does not expand back"
    facs.sort(key=lambda de: (max(b for b, _ in de[0]), max(j for _, j in de[0])))
    parts = []; Lpow = 0; Monly = {(0, 0): 1}          # the Q-only factors are merged, so (1 - M^2)(1 + M^2) -> (1 - M^4)
    for d, e in facs:
        if max(b for b, _ in d) == 0: Monly = pmul(Monly, ppow({(0, j): c for (_, j), c in d.items()}, e)); continue
        if len(d) == 1:
            ((b, j), c), = d.items(); sign *= c ** e; Lpow += e * b; Monly = pmul(Monly, {(0, e * j): 1}); continue
        coeffs = {}
        for (b, j), c in d.items(): coeffs.setdefault(b, {})[(0, j)] = c
        pcs = op_pieces(st, coeffs, names, outer, 'binomial', None, 0, check)
        if pcs[0][0] < 0: pcs = [(-s, body) for s, body in pcs]; sign *= (-1) ** e
        parts.append(st.paren(_join(pcs), e) if len(pcs) > 1 else pcs[0][1] + st.pow(e))
    Fm = Factored(Monly, factor if factor in ('none', 'binomial', 'full') else 'auto')
    content, Fm.content = Fm.content, 1                  # the integer content leads the product
    sm, bm = render_coeff(st, Fm, names); sign *= sm
    head = st.mul.join(x for x in (str(content) if content != 1 else '', _outer(st, outer, Lpow)) if x)
    body = st.mul.join(([head] if head else []) + parts + ([bm] if bm != '1' else [])) or '1'
    return ('-' if sign < 0 else '') + body


# ----------------------------------------------------------------------------------------------------------------------
# reading a printed operator back
# ----------------------------------------------------------------------------------------------------------------------
VARS = 'qQxEML'

def _tokens(text):
    t = text
    t = re.sub(r'(?m)^\s*[#%].*$', '', t)
    if '=' in t: t = t.split('=', 1)[1]
    t = t.replace(r'\begin{aligned}', ' ').replace(r'\end{aligned}', ' ').replace('&', ' ').replace('\\\\', ' ')
    t = t.replace(r'\left(', '(').replace(r'\right)', ')').replace(r'\cdot', '*').replace(r'\,', ' ').replace(r'\quad', ' ')
    t = re.sub(r'\\Phi_\{(\d+)\}', lambda m: ' Φ' + m.group(1) + ' ', t)
    t = re.sub(r'Phi_(\d+)', lambda m: ' Φ' + m.group(1) + ' ', t)
    t = re.sub(r'Φ([₀₁₂₃₄₅₆₇₈₉]+)', lambda m: ' Φ' + m.group(1).translate(str.maketrans('₀₁₂₃₄₅₆₇₈₉', '0123456789')) + ' ', t)
    t = re.sub(r'[⁻⁰¹²³⁴⁵⁶⁷⁸⁹]+', lambda m: '^(' + m.group(0).translate(str.maketrans('⁻⁰¹²³⁴⁵⁶⁷⁸⁹', '-0123456789')) + ')', t)
    t = t.replace('{', '(').replace('}', ')').replace('−', '-').replace('·', '*').replace('×', '*')
    toks = []
    for m in _TOK.finditer(t):
        kind = m.lastgroup
        if kind == 'ws': continue
        if kind == 'bad': raise ValueError("cannot read %r at %r" % (m.group(0), t[max(0, m.start() - 20):m.start() + 20]))
        if kind == 'PHI': toks.append(('PHI', int(m.group('phin'))))
        elif kind == 'NUM': toks.append(('NUM', int(m.group(0))))
        elif kind == 'VAR': toks.append(('VAR', m.group(0)))
        else: toks.append((m.group(0), m.group(0)))
    return toks

_TOK = re.compile(r'(?P<ws>\s+)|(?P<PHI>Φ(?P<phin>\d+))|(?P<NUM>\d+)|(?P<VAR>[%s])|(?P<op>[-+*^()])|(?P<bad>.)' % VARS)

def _add(f, g, s=1):
    """f + s g, in place in f."""
    out = f
    for k, c in g.items():
        v = out.get(k, 0) + s * c
        if v: out[k] = v
        else: out.pop(k, None)
    return out

def _mul(f, g):
    out = {}
    for k1, c1 in f.items():
        for k2, c2 in g.items():
            k = tuple(a + b for a, b in zip(k1, k2)); out[k] = out.get(k, 0) + c1 * c2
    return {k: c for k, c in out.items() if c}

def parse(text):
    """A printed operator (any style) as {(eq, eQ, ex, eE, eM, eL): c}.  Text before the first '=' and comment lines
    (#, %) are ignored; E is treated as commuting, which is right because it is always written rightmost."""
    toks = _tokens(text); pos = [0]; Z = (0,) * len(VARS); one = {Z: 1}
    def peek(): return toks[pos[0]][0] if pos[0] < len(toks) else None
    def eat(t=None):
        tok = toks[pos[0]]
        if t and tok[0] != t: raise ValueError("expected %s, got %s" % (t, tok))
        pos[0] += 1; return tok
    def expr():
        s = 1
        if peek() in ('+', '-'): s = -1 if eat()[0] == '-' else 1
        f = {k: s * c for k, c in term().items()}
        while peek() in ('+', '-'):
            s = -1 if eat()[0] == '-' else 1; f = _add(f, term(), s)
        return f
    def term():
        fs = [factor()]
        while peek() in ('*', 'NUM', 'VAR', 'PHI', '('):
            if peek() == '*': eat()
            fs.append(factor())
        fs.sort(key=len, reverse=True)                # the long core first, then the short factors one by one
        f = fs[0]
        for g in fs[1:]: f = _mul(f, g)
        return f
    def exponent():
        if peek() == '(':
            eat(); s = -1 if peek() == '-' and eat() else 1; n = eat('NUM')[1]; eat(')'); return s * n
        s = -1 if peek() == '-' and eat() else 1; return s * eat('NUM')[1]
    def factor():
        tok = eat()
        if tok[0] == 'NUM': f = {Z: tok[1]}
        elif tok[0] == 'VAR':
            k = [0] * len(VARS); k[VARS.index(tok[1])] = 1; f = {tuple(k): 1}
        elif tok[0] == '(': f = expr(); eat(')')
        elif tok[0] == 'PHI':
            eat('('); m = expr(); eat(')'); f = {}
            for c in reversed(cyclotomic(tok[1])): f = _add(_mul(f, m), {Z: c}) if f else {Z: c}
        else: raise ValueError("unexpected %s" % (tok,))
        if peek() == '^':
            eat(); n = exponent()
            if len(f) == 1 and n >= 0:                # a monomial: scale the exponents (q^1300 is one step, not 1300)
                (k, c), = f.items(); f = {tuple(n * x for x in k): c ** n}
            elif n >= 0:
                g = one
                for _ in range(n): g = _mul(g, f)
                f = g
            else:
                (k, c), = f.items(); assert abs(c) == 1, "negative power of a non-monomial"
                f = {tuple(n * x for x in k): (c if n % 2 else 1)}
        return f
    f = expr()
    if pos[0] != len(toks): raise ValueError("trailing input at token %d: %s" % (pos[0], toks[pos[0]:pos[0] + 5]))
    return f

def parse_op(text, kind='A', convention='Q'):
    """A printed operator back in the stored convention {(b, j, e): c}."""
    out = {}
    for (eq, eQ, ex, eE, eM, eL), c in parse(text).items():
        assert eM == 0 and eL == 0, "M, L appear only in the q = 1 form"
        if convention == 'x': assert eQ == 0; k = (eE, ex, eq)
        else: assert ex == 0; k = (eE, eQ, eq + (eQ if kind == 'A' else 0))
        out[k] = out.get(k, 0) + c
    return {k: c for k, c in out.items() if c}

def parse_eps(text):
    """A printed q = 1 form back as {(b, j): c} (Q^j = M^(2j), E^b = L^b)."""
    out = {}
    for (eq, eQ, ex, eE, eM, eL), c in parse(text).items():
        assert eq == 0 and ex == 0 and eM % 2 == 0
        k = (eE + eL, eQ + eM // 2); out[k] = out.get(k, 0) + c
    return {k: c for k, c in out.items() if c}


def action_legend(kind='A', convention='Q', style='unicode'):
    """The multiplication operator follows the sequence's own index."""
    seq, idx = ('J', 'N') if kind == 'A' else ('C', 'k')
    variable = 'x' if convention == 'x' else 'Q'
    exponent = 'N-1' if kind == 'A' and convention == 'x' else idx
    prefix = '% ' if style == 'latex' else '# '
    return prefix + '(E {0})({1}) = {0}({1}+1); ({2} {0})({1}) = q^({3}) {0}({1}); E{2} = q{2}E'.format(seq, idx, variable, exponent)


def summary(u, kind):
    v = to_Q(u, kind); ex = [i for (_, _, i) in v]
    return "order %d, Q-degree %d, %d q-monomials in %d cells, q-exponents %d..%d (Q-form)" % (
        max(b for b, _, _ in u), max(j for _, j, _ in u), len(u), len({(b, j) for b, j, _ in u}), min(ex), max(ex))


if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser(description='Print stored q-holonomic operators in Garoufalidis E, Q notation.')
    ap.add_argument('knots', nargs='+')
    ap.add_argument('--kind', default='both', help='A (Ahat), C (rec_C) or both')
    ap.add_argument('--style', default='unicode', choices=['unicode', 'EQ', 'ascii', 'latex'])
    ap.add_argument('--factor', default='auto', choices=['auto', 'full', 'binomial', 'none'])
    ap.add_argument('--convention', default='Q', choices=['Q', 'x'])
    ap.add_argument('--q1', action='store_true', help='the q = 1 specialisation (the AJ side)')
    ap.add_argument('--ML', action='store_true', help='with --q1: in M, L (Q -> M^2, E -> L)')
    ap.add_argument('--per-coeff', action='store_true', help='with --q1: per L-coefficient, not the whole factorisation')
    ap.add_argument('--orient', default='', help="with --q1: 'L', 'M' or 'LM' for check_aj's L -> 1/L, M -> 1/M; 'aj' finds it")
    ap.add_argument('--max-core', type=int, default=None, help='abbreviate cores with more terms than this')
    ap.add_argument('--one-line', action='store_true'); ap.add_argument('--normalise', action='store_true')
    ap.add_argument('--source', default='json', choices=['json', 'store'])
    a = ap.parse_args()
    kinds = ['A', 'C'] if a.kind == 'both' else [a.kind]
    for knot in a.knots:
        for kind in kinds:
            try: u, kind = load(knot, kind, a.source)
            except (LookupError, FileNotFoundError) as e: print("%s %s: %s" % (knot, kind, e)); continue
            ori = (-1 if 'L' in a.orient.upper() else 1, -1 if 'M' in a.orient.upper() else 1)
            if a.orient == 'aj' and kind == 'A':
                sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(ROOT, 'skein'))
                from check_aj import check
                ok, o, _ = check(knot, u); ori = o if ok else (1, 1)
            print(("%% %s %s: %s" if a.style == 'latex' else "# %s %s: %s") % (knot, 'Ahat' if kind == 'A' else 'rec_C', summary(u, kind)))
            if not a.q1: print(action_legend(kind, a.convention, a.style))
            print(pretty(u, kind, a.style, knot, q1=a.q1, vars='ML' if a.ML else 'QE', orient=ori, factor=a.factor,
                         convention=a.convention, max_core=a.max_core, lines=not a.one_line, norm=a.normalise,
                         whole=False if a.per_coeff else None))
            print()
