"""J-coordinates for Brown-Jordan elements: evaluate eliminated elements (Laurent polynomials in M, L with coefficients
in Q(t), t = q^{1/2}) on the unnormalised coloured Jones f(N) = (q^N - 1)/(q - 1) * J(N)/[N] mod p at q = t0^2, with
M -> t^N (times t^mshift), L -> e2 t^gamma shift(+1); the residual g = E f should be a short exponential sum
(its order-1 annihilator has small x-degree) when E is a unit times the non-abelian factor."""
import re, json
from sage.all import PolynomialRing, QQ, sage_eval, GF, matrix, FractionField
P0 = 2147483647; T0 = 5
Rt = FractionField(PolynomialRing(QQ, 't')); tt = Rt.gen()
def ev(c, p=P0, t0=T0):
    if re.fullmatch(r'-?\d+', c.strip()): return int(c) % p
    v = Rt(sage_eval(c, locals={'t': tt})); num, den = v.numerator(), v.denominator()
    pe = lambda poly: sum(int(a) * pow(t0, i, p) for i, a in enumerate(poly.list())) % p
    return pe(num) * pow(pe(den), p - 2, p) % p
def parse_elements(path, p=P0, t0=T0):
    els = []
    for line in open(path):
        if line.startswith('ELEMENT:'):
            els.append({(int(m.group(2)), int(m.group(3))): ev(m.group(1), p, t0)
                        for m in re.finditer(r'\(([^()]*(?:\([^()]*\)[^()]*)*)\)\*M\^(-?\d+)\*L\^(-?\d+)', line)})
    return els
def jseq(path, p=P0, t0=T0, unnorm=True, kappa=2):
    """our q = t0^kappa (kappa = 4 when the elements' t is Brown-Jordan's qrt2 = q^{1/4})"""
    data = json.load(open(path))['values']; NJ = max(int(k) for k in data); q0 = pow(t0, kappa, p)
    def parse(s):
        d = {}
        for term in s.split(' + '):
            mm = re.match(r'^(-?\d+)\*q\^(-?\d+)$', term.strip())
            if mm: d[int(mm.group(2))] = int(mm.group(1))
            else: d[0] = int(term)
        return d
    J = {N: sum(c * pow(q0, e % (p - 1), p) for e, c in parse(data[str(N)]['J_normalised_q']).items()) % p for N in range(1, NJ + 1)}
    if unnorm:
        qi = pow(q0 - 1, p - 2, p); J = {N: J[N] * ((pow(q0, N, p) - 1) * qi % p) % p for N in J}
    return J
def apply(E, seq, e2, gamma, s=1, order='ML', mscale=1, mshift=0, p=P0, t0=T0):
    bs = [b for a, b in E]; lo = 1 - min(min(bs) * s, max(bs) * s); hi = max(seq) - max(min(bs) * s, max(bs) * s)
    Lf = e2 * pow(t0, gamma % (p - 1), p) % p; Lfi = pow(Lf, p - 2, p)
    out = {}
    for N in range(lo, hi + 1):
        acc = 0
        for (a, b), c in E.items():
            v = seq[N + b * s] * (pow(Lf, b, p) if b >= 0 else pow(Lfi, -b, p)) % p
            Nm = N if order == 'ML' else N + b * s
            Mn = pow(t0, (mscale * Nm + mshift) % (p - 1), p)
            acc = (acc + c * pow(Mn, a % (p - 1), p) % p * v) % p
        out[N] = acc
    return out
def exp_degree(g, dmax=12, p=P0, t0=T0, kappa=2):
    """smallest D with alpha(x) g(N+1) + beta(x) g(N) = 0, deg <= D, x = q0^N; None if none up to dmax"""
    F = GF(p); q0 = pow(t0, kappa, p); Ns = sorted(g)
    if all(v == 0 for v in g.values()): return -1
    for D in range(0, dmax + 1):
        rows = []
        for N in Ns[:-1]:
            x = pow(q0, N, p); xp = [pow(x, i, p) for i in range(D + 1)]
            rows.append([g[N + 1] * xi % p for xi in xp] + [g[N] * xi % p for xi in xp])
        if len(rows) < 2 * (D + 1) + 2: return None
        if matrix(F, rows).right_kernel().dimension() > 0: return D
    return None
def test_elements(els, seq, gammas=range(-10, 11), dmax=12, kappa=4, mscale=2):
    """for each (e2, gamma): residual exponential degrees of all elements; returns the best (min max-degree) hit"""
    best = None
    for e2 in (1, -1):
        for gamma in gammas:
            degs = [exp_degree(apply(E, seq, e2, gamma, mscale=mscale), dmax, kappa=kappa) for E in els]
            if all(d is not None for d in degs):
                score = max(degs)
                if best is None or score < best[0]: best = (score, e2, gamma, degs)
    return best
def poly_in_x(g, kmin=-4, kmax=24, p=P0, t0=T0, kappa=4):
    """is g(N) = sum_{k=kmin}^{kmax} c_k x^k with x = q0^N (an exponential sum with integer exponents)?  Returns the number of
    nonzero c_k or None."""
    F = GF(p); q0 = pow(t0, kappa, p); Ns = sorted(g)
    if all(v == 0 for v in g.values()): return 0
    if len(Ns) < kmax - kmin + 3: raise ValueError('need at least %d values' % (kmax - kmin + 3))
    rows = [[pow(q0, (k * N) % (p - 1), p) for k in range(kmin, kmax + 1)] for N in Ns]
    A = matrix(F, rows); y = vector(F, [g[N] for N in Ns])
    try: c = A.solve_right(y)
    except ValueError: return None
    return sum(1 for v in c if v)
from sage.all import vector
