#!/usr/bin/env python3
"""
Coloured Jones polynomials by Kauffman–Lins recoupling with the Kauffman variable A
specialised to K points of GF(p) at once (numpy vectors), then interpolation in q = A^-4
and Chinese remaindering over primes.  Same skein-theoretic evaluation as recoupling.py
(twists, 6j-symbols, Markov / plat closures), no rational-function arithmetic.

    python3 modjones.py --braid "-1 2 2 2 -1 2 2 2" --strands 3 --nmax 20 --out 8_5.json
    python3 modjones.py --bridge 6_2 --nmax 30                 # 4-plat route

Output per N: J_K(N)/[N] as an integer Laurent polynomial in q (Sage's convention, J_unknot = 1),
in Le's normalisation J_K(N) = [N] * that (q = A^-4).
"""
import sys, json, time, argparse, random
import numpy as np

PRIMES = [2147483647, 2147483629, 2147483587, 2147483579, 2147483563, 2147483549, 2147483543, 2147483497]

class ModPoints(object):
    """Arithmetic on numpy vectors over GF(p): all quantities are vectors indexed by the evaluation point."""
    def __init__(self, p, points):
        self.p = p; self.a = np.array(points, dtype=np.int64); self.K = len(points)
        self.cache = {}
        self.ainv = self.inv(self.a)
    def mul(self, x, y): return (x * y) % self.p
    def add(self, x, y): return (x + y) % self.p
    def sub(self, x, y): return (x - y) % self.p
    def neg(self, x): return (-x) % self.p
    def inv(self, x):
        """x^(p-2) by square-and-multiply on the whole vector."""
        e = self.p - 2; r = np.ones_like(x); b = x % self.p
        while e:
            if e & 1: r = (r * b) % self.p
            b = (b * b) % self.p; e >>= 1
        return r
    def scal(self, c): return np.full(self.K, c % self.p, dtype=np.int64)
    def apow(self, k):
        key = ('apow', k)
        if key not in self.cache:
            base = self.a if k >= 0 else self.ainv
            self.cache[key] = self.powv(base, abs(k))
        return self.cache[key]
    def powv(self, x, e):
        r = np.ones(self.K, dtype=np.int64); b = x.copy()
        while e:
            if e & 1: r = (r * b) % self.p
            b = (b * b) % self.p; e >>= 1
        return r
    def qint(self, n):
        key = ('qint', n)
        if key not in self.cache:
            if n == 0: self.cache[key] = np.zeros(self.K, dtype=np.int64)
            else:
                num = self.sub(self.apow(2 * n), self.apow(-2 * n)); den = self.sub(self.apow(2), self.apow(-2))
                self.cache[key] = self.mul(num, self.inv(den))
        return self.cache[key]
    def qfact(self, n):
        key = ('qfact', n)
        if key not in self.cache:
            r = np.ones(self.K, dtype=np.int64)
            for k in range(1, n + 1): r = self.mul(r, self.qint(k))
            self.cache[key] = r
        return self.cache[key]
    def qfact_inv(self, n):
        key = ('qfacti', n)
        if key not in self.cache: self.cache[key] = self.inv(self.qfact(n))
        return self.cache[key]
    def Delta(self, n):
        v = self.qint(n + 1)
        return v if n % 2 == 0 else self.neg(v)
    def theta(self, a, b, c):
        key = ('theta', a, b, c)
        if key not in self.cache:
            m = (a + b - c) // 2; n = (b + c - a) // 2; q = (a + c - b) // 2
            v = self.mul(self.mul(self.qfact(m + n + q + 1), self.qfact(m)), self.mul(self.qfact(n), self.qfact(q)))
            v = self.mul(v, self.mul(self.qfact_inv(m + n), self.mul(self.qfact_inv(n + q), self.qfact_inv(m + q))))
            if (m + n + q) % 2: v = self.neg(v)
            self.cache[key] = v
        return self.cache[key]
    def theta_inv(self, a, b, c):
        key = ('thetai', a, b, c)
        if key not in self.cache: self.cache[key] = self.inv(self.theta(a, b, c))
        return self.cache[key]
    def tet(self, a, b, e, c, d, f):
        key = ('tet', a, b, e, c, d, f)
        if key in self.cache: return self.cache[key]
        a_i = [(a + d + e) // 2, (b + c + e) // 2, (a + b + f) // 2, (c + d + f) // 2]
        b_j = [(b + d + e + f) // 2, (a + c + e + f) // 2, (a + b + c + d) // 2]
        m = max(a_i); M = min(b_j)
        I = np.ones(self.K, dtype=np.int64)
        for bj in b_j:
            for ai in a_i: I = self.mul(I, self.qfact(bj - ai))
        E = np.ones(self.K, dtype=np.int64)
        for x in (a, b, c, d, e, f): E = self.mul(E, self.qfact_inv(x))
        s = np.zeros(self.K, dtype=np.int64)
        for k in range(m, M + 1):
            term = self.qfact(k + 1)
            for ai in a_i: term = self.mul(term, self.qfact_inv(k - ai))
            for bj in b_j: term = self.mul(term, self.qfact_inv(bj - k))
            s = self.add(s, term if k % 2 == 0 else self.neg(term))
        v = self.mul(self.mul(I, E), s)
        self.cache[key] = v
        return v
    def recouple(self, a, b, i, c, d, j):
        """{a b i; c d j}: (a,b)->i,(c,d)->i  ==>  (a,d)->j,(b,c)->j; = Tet[a d i; c b j] Delta_j / (theta(a,d,j) theta(b,c,j))"""
        key = ('6j', a, b, i, c, d, j)
        if key not in self.cache:
            if not (adm(a, b, i) and adm(c, d, i) and adm(a, d, j) and adm(b, c, j)):
                self.cache[key] = np.zeros(self.K, dtype=np.int64)
            else:
                v = self.mul(self.tet(a, d, i, c, b, j), self.Delta(j))
                v = self.mul(v, self.mul(self.theta_inv(a, d, j), self.theta_inv(b, c, j)))
                self.cache[key] = v
        return self.cache[key]
    def twist(self, a, b, c, sign):
        key = ('tw', a, b, c, sign)
        if key not in self.cache:
            e = (c * (c + 2) - a * (a + 2) - b * (b + 2)) // 2
            v = self.apow(e if sign > 0 else -e)
            if ((a + b - c) // 2) % 2: v = self.neg(v)
            self.cache[key] = v
        return self.cache[key]
    def fsandwich(self, x, y, n, sign):
        """sigma acting on the label c between x and y (all strands n): dict (c_old, c_new) -> vector."""
        key = ('F', x, y, n, sign)
        if key in self.cache: return self.cache[key]
        cs = [c for c in range(abs(x - n), x + n + 1, 2) if adm(c, n, y)]
        es = [e for e in range(0, 2 * n + 1, 2) if adm(x, e, y)]
        M = {}
        f1 = {(c, e): self.recouple(x, n, c, n, y, e) for c in cs for e in es}
        f2 = {(e, c): self.recouple(n, n, e, y, x, c) for c in cs for e in es}
        tw = {e: self.twist(n, n, e, sign) for e in es}
        for c in cs:
            for c2 in cs:
                s = np.zeros(self.K, dtype=np.int64)
                for e in es:
                    s = self.add(s, self.mul(self.mul(f1[(c, e)], tw[e]), f2[(e, c2)]))
                M[(c, c2)] = s
        self.cache[key] = (cs, M)
        return self.cache[key]

def adm(a, b, c):
    return (a + b + c) % 2 == 0 and abs(a - b) <= c <= a + b

def plat_closure_mod(mp, word, n):
    """4-plat, colour n: state = vector over the channel c of strands (1,2); total label 0."""
    cs = list(range(0, 2 * n + 1, 2))
    vec = {0: np.ones(mp.K, dtype=np.int64)}
    for letter in word:
        k = abs(letter); sign = 1 if letter > 0 else -1
        if k in (1, 3):
            vec = {c: mp.mul(v, mp.twist(n, n, c, sign)) for c, v in vec.items()}
        else:
            _, M = mp.fsandwich(n, n, n, sign)
            new = {}
            for c, v in vec.items():
                for c2 in cs:
                    m = M.get((c, c2))
                    if m is None: continue
                    t = mp.mul(v, m)
                    new[c2] = mp.add(new[c2], t) if c2 in new else t
            vec = new
    v0 = vec.get(0, np.zeros(mp.K, dtype=np.int64))
    return mp.mul(v0, mp.mul(mp.Delta(n), mp.Delta(n)))

def markov_closure_mod(mp, word, m, n):
    """Markov closure of an m-strand braid (m <= 3), colour n: sum_j Delta_j tr rho_j(beta)."""
    total = np.zeros(mp.K, dtype=np.int64)
    if m == 1:
        return mp.Delta(n)
    if m == 2:
        for j in range(0, 2 * n + 1, 2):
            v = np.ones(mp.K, dtype=np.int64)
            for letter in word: v = mp.mul(v, mp.twist(n, n, j, 1 if letter > 0 else -1))
            total = mp.add(total, mp.mul(mp.Delta(j), v))
        return total
    assert m == 3
    for j in range((3 * n) % 2, 3 * n + 1, 2):
        basis = [c for c in range(0, 2 * n + 1, 2) if adm(c, n, j)]
        if not basis: continue
        # rho_j(beta) as a dict matrix over basis, columns = starting basis element
        # propagate each basis vector; sigma_1 diagonal (twist in c), sigma_2 = fsandwich(x=n, y=j)
        Fpos = mp.fsandwich(n, j, n, 1)[1]; Fneg = mp.fsandwich(n, j, n, -1)[1]
        tr = np.zeros(mp.K, dtype=np.int64)
        for c0 in basis:
            vec = {c0: np.ones(mp.K, dtype=np.int64)}
            for letter in word:
                k = abs(letter); sign = 1 if letter > 0 else -1
                if k == 1:
                    vec = {c: mp.mul(v, mp.twist(n, n, c, sign)) for c, v in vec.items()}
                else:
                    M = Fpos if sign > 0 else Fneg
                    new = {}
                    for c, v in vec.items():
                        for c2 in basis:
                            mm = M.get((c, c2))
                            if mm is None: continue
                            t = mp.mul(v, mm)
                            new[c2] = mp.add(new[c2], t) if c2 in new else t
                    vec = new
            if c0 in vec: tr = mp.add(tr, vec[c0])
        total = mp.add(total, mp.mul(mp.Delta(j), tr))
    return total

def plat_writhe(word, m=4):
    L = len(word)
    def step(pos, letter):
        k = abs(letter)
        return k + 1 if pos == k else (k if pos == k + 1 else pos)
    orient = {}; visited = set(); pos = 1; level = 0; d = 1
    while (level, pos, d) not in visited:
        visited.add((level, pos, d)); orient[(level, pos)] = d
        if d == 1:
            if level == L: pos = pos + 1 if pos % 2 == 1 else pos - 1; d = -1
            else: pos = step(pos, word[level]); level += 1
        else:
            if level == 0: pos = pos + 1 if pos % 2 == 1 else pos - 1; d = 1
            else: level -= 1; pos = step(pos, word[level])
    assert len(orient) == m * (L + 1), "plat closure is not a knot"
    w = 0
    for i, letter in enumerate(word):
        k = abs(letter); w += (1 if letter > 0 else -1) * (1 if orient[(i, k)] == orient[(i, k + 1)] else -1)
    return w

def interpolate_laurent(mp, q_pts, values, E):
    """Find the Laurent polynomial P(q) = sum_{e=-E}^{E} p_e q^e through (q_pts, values) mod p:
    solve for the polynomial Q(q) = q^E P(q) of degree <= 2E by Newton interpolation on the
    first 2E+1 points; return coefficients dict and the residual on the remaining points."""
    p = mp.p; n = 2 * E + 1
    assert len(q_pts) >= n + 1, "need more points"
    xs = [int(x) for x in q_pts[:n]]; ys = [int((v * pow(int(x), E, p)) % p) for x, v in zip(q_pts[:n], values[:n])]
    # Newton divided differences (scalar loop over n, vectorised inner)
    coef = list(ys)
    xs_np = np.array(xs, dtype=object)
    for k in range(1, n):
        for i in range(n - 1, k - 1, -1):
            den = (xs[i] - xs[i - k]) % p
            coef[i] = ((coef[i] - coef[i - 1]) * pow(den, p - 2, p)) % p
    # expand Newton form to monomial coefficients
    poly = [0] * n
    poly[0] = coef[n - 1]
    deg = 0
    for i in range(n - 2, -1, -1):
        # poly = poly*(q - xs[i]) + coef[i]
        new = [0] * (deg + 2)
        for d in range(deg + 1):
            new[d + 1] = (new[d + 1] + poly[d]) % p
            new[d] = (new[d] - poly[d] * xs[i]) % p
        new[0] = (new[0] + coef[i]) % p
        poly = new; deg += 1
    # check on the extra points
    for x, v in zip(q_pts[n:], values[n:]):
        x = int(x); acc = 0
        for d in range(deg, -1, -1): acc = (acc * x + poly[d]) % p
        if acc != int((v * pow(x, E, p)) % p): return None
    return {d - E: c for d, c in enumerate(poly) if c}

def crt_lift(residues, primes):
    """residues: list of dicts e -> coeff mod p_i; returns dict e -> symmetric integer."""
    from functools import reduce
    Mtot = reduce(lambda x, y: x * y, primes)
    out = {}
    exps = set().union(*[set(r) for r in residues])
    for e in exps:
        x = 0
        for r, pi in zip(residues, primes):
            Mi = Mtot // pi; yi = pow(Mi, pi - 2, pi)
            x += r.get(e, 0) * Mi * yi
        x %= Mtot
        if x > Mtot // 2: x -= Mtot
        if x: out[e] = x
    return out

def coloured_jones_mod(word, m, n_colour, route, primes, E, extra=8, seed=1):
    """P = J/[N] with N = n_colour+1, as integer Laurent polynomial in q via CRT; returns (dict, band)."""
    N = n_colour + 1
    w = plat_writhe(word) if route == 'plat' else sum(1 if l > 0 else -1 for l in word)
    residues = []
    for pi in primes:
        rng = random.Random(seed * 1000003 + pi)
        pts = []; qs = set()
        while len(pts) < 2 * E + 1 + extra:
            a = rng.randrange(2, pi - 1)
            q = pow(a, pi - 1 - 4, pi)       # a^-4
            if q in qs or pow(a, 4, pi) == 1: continue
            # [k](a) != 0 for k <= 3N+3: a^{4k} != 1
            qs.add(q); pts.append(a)
        mp = ModPoints(pi, pts)
        # exclude points where some needed quantum integer vanishes
        ok = np.ones(mp.K, dtype=bool)
        for k in range(1, 3 * N + 4): ok &= (mp.qint(k) != 0)
        if not ok.all():
            mp = ModPoints(pi, [a for a, o in zip(pts, ok) if o])
        val = plat_closure_mod(mp, word, n_colour) if route == 'plat' else markov_closure_mod(mp, word, m, n_colour)
        # J = (-1)^n * val * framing^{-w},  framing kink = (-1)^n A^{n(n+2)}
        J = mp.mul(val, mp.apow(-w * n_colour * (n_colour + 2)))
        if (n_colour * (w + 1)) % 2: J = mp.neg(J)
        P = mp.mul(J, mp.inv(mp.qint(N)))
        q_pts = [pow(int(a), pi - 1 - 4, pi) for a in mp.a]
        res = interpolate_laurent(mp, q_pts, [int(v) for v in P], E)
        if res is None: return None
        residues.append(res)
        if len(residues) >= 2:
            lift_prev = crt_lift(residues[:-1], primes[:len(residues) - 1]); lift_now = crt_lift(residues, primes[:len(residues)])
            if lift_prev == lift_now: return lift_now, len(residues)
    return crt_lift(residues, primes[:len(residues)]), len(residues)

def degree_bound(N, crossings):
    """Le, Prop. 2.1: the breadth of J_K(N) in t = A is at most 2k(N-1)^2 + 2(N-1)(k+2) for a
    k-crossing diagram; in q = A^-4 that is a quarter of it.  The polynomial need not be centred,
    so the window [-E, E] takes E = the full q-breadth (plus a margin)."""
    k = crossings
    return (2 * k * (N - 1) ** 2 + 2 * (N - 1) * (k + 2)) // 4 + N + 2

BRIDGE = {"3_1": (3, 1), "4_1": (5, 2), "5_1": (5, 1), "5_2": (7, 3), "6_1": (9, 2), "6_2": (11, 3), "6_3": (13, 5),
          "7_1": (7, 1), "7_2": (11, 2), "7_3": (13, 3), "7_4": (15, 4), "7_5": (17, 7), "7_6": (19, 7), "7_7": (21, 8),
          "8_1": (13, 2), "8_2": (17, 3), "8_3": (17, 4), "8_4": (19, 5), "8_6": (23, 10), "8_7": (23, 9), "8_8": (25, 9),
          "8_9": (25, 7), "8_11": (27, 10), "8_12": (29, 12), "8_13": (29, 11), "8_14": (31, 12)}
def cont_frac_odd(p, q):
    cs = []; a, b = p, q
    while b: c, r = divmod(a, b); cs.append(c); a, b = b, r
    if len(cs) % 2 == 0: cs = cs[:-1] + [cs[-1] - 1, 1]
    return cs
def plat_word(cf):
    w = []
    for i, c in enumerate(cf):
        gen = 2 if i % 2 == 0 else 1; sgn = 1 if i % 2 == 0 else -1
        w += [sgn * gen if c > 0 else -sgn * gen] * abs(c)
    return w
def fmt(P):
    return ' + '.join('%d*q^%d' % (c, e) if e else '%d' % c for e, c in sorted(P.items()))

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--braid'); ap.add_argument('--strands', type=int); ap.add_argument('--bridge')
    ap.add_argument('--nmax', type=int, default=6); ap.add_argument('--nmin', type=int, default=1)
    ap.add_argument('--out'); ap.add_argument('--crossings', type=int, help='crossing number for the degree bound (default: length of the word)')
    args = ap.parse_args()
    if args.bridge:
        p_, q_ = BRIDGE[args.bridge] if args.bridge in BRIDGE else [int(x) for x in args.bridge.split()]
        word = plat_word(cont_frac_odd(p_, q_)); m = 4; route = 'plat'
    else:
        word = [int(x) for x in args.braid.split()]; m = args.strands or max(abs(x) for x in word) + 1; route = 'markov'
    c = args.crossings or len(word)
    results = {}
    if args.out:
        try: results = json.load(open(args.out))['values']
        except Exception: results = {}
    for N in range(args.nmin, args.nmax + 1):
        if str(N) in results: continue
        t0 = time.time(); E = degree_bound(N, c)
        out = coloured_jones_mod(word, m, N - 1, route, PRIMES, E)
        if out is None: print("N=%d: interpolation failed (raise the degree bound)" % N); break
        P, nprimes = out
        dt = time.time() - t0
        results[str(N)] = {'J_normalised_q': fmt(P), 'terms': len(P), 'primes': nprimes, 'seconds': round(dt, 1), 'points': 2 * E + 9}
        print("N=%2d: %6.1f s, %d terms, %d primes, %d points" % (N, dt, len(P), nprimes, 2 * E + 9), flush=True)
        if args.out:
            json.dump({'word': word, 'strands': m, 'route': route, 'values': results}, open(args.out, 'w'), indent=1)
