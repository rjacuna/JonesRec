"""Find the change of variables between Brown-Jordan's (t = q^{1/2}, M, L) and our J_K(N) (Laurent polynomial in q,
J_unknot = 1, values J(1..Nmax)) by testing the eliminated elements on the J data in GF(p) at a point t0:
    q  = t^kappa,   (M f)(N) = e1 t^beta t^{mu N} f(N),   (L f)(N) = e2 t^gamma t^{nu N} f(N + s),   optionally J(q) -> J(1/q).
For each substitution the sequences (P_e J)(N) are formed for every element e; we test (a) P_e J = 0, (b) P_e J geometric
in N (so that a monomial left cofactor (L - t^c) homogenises it), (c) a left cofactor L*alpha(M) + beta(M), deg <= D0.

    sage -python bj_normalise.py ELEMENTS.log KNOT_cjones.json [--p P --t0 T0] [--nmax N]
"""
import sys, re, json, itertools
import numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from pmbasis import rref_mod
from sage.all import PolynomialRing, QQ, sage_eval
args = sys.argv[1:]
elog, jpath = args[0], args[1]
def opt(name, default, typ=int):
    return typ(args[args.index(name) + 1]) if name in args else default
ORDER = args[args.index('--order') + 1] if '--order' in args else 'ML'
p = opt('--p', 2147483647); t0 = opt('--t0', 5) % p; D0 = opt('--d0', 6); NMAX = opt('--nmax', 0)
Rt = PolynomialRing(QQ, 't').fraction_field(); tt = Rt.gen()
def ev(c):
    """coefficient string -> value mod p at t = t0"""
    if re.fullmatch(r'-?\d+', c.strip()): return int(c) % p
    v = Rt(sage_eval(c, locals={'t': tt}))
    num = v.numerator(); den = v.denominator()
    def pe(poly): return sum(int(a) * pow(t0, i, p) for i, a in enumerate(poly.list())) % p
    return pe(num) * pow(pe(den), p - 2, p) % p
elements = []
for line in open(elog):
    if not line.startswith('ELEMENT:'): continue
    terms = {}
    for m in re.finditer(r'\(([^()]*(?:\([^()]*\)[^()]*)*)\)\*M\^(-?\d+)\*L\^(-?\d+)', line):
        terms[(int(m.group(2)), int(m.group(3)))] = ev(m.group(1))
    elements.append(terms)
print("%d elements, term counts %s, M-powers %s, L-powers %s" % (len(elements), [len(e) for e in elements],
      sorted({a for e in elements for a, b in e})[:8], sorted({b for e in elements for a, b in e})))
data = json.load(open(jpath))['values']; NJ = max(int(k) for k in data)
if NMAX: NJ = min(NJ, NMAX)
def parse(s):
    d = {}
    for term in s.split(' + '):
        mm = re.match(r'^(-?\d+)\*q\^(-?\d+)$', term.strip())
        if mm: d[int(mm.group(2))] = int(mm.group(1))
        else: d[0] = int(term)
    return d
Jpolys = [parse(data[str(N)]['J_normalised_q']) for N in range(1, NJ + 1)]
UNNORM = '--unnorm' in args
def Jvals(Q):
    Qi = pow(Q, p - 2, p)
    v = np.array([sum(c % p * (pow(Q, e, p) if e >= 0 else pow(Qi, -e, p)) for e, c in J.items()) % p for J in Jpolys], dtype=np.int64)
    if UNNORM:
        # multiply by the quantum integer [N] = (Q^{N/2} - Q^{-N/2})/(Q^{1/2} - Q^{-1/2}) = (u^N - u^-N)/(u - u^-1) with u^2 = Q,
        # u = t0^(kappa/2) when kappa is even, else use (Q^N - 1)/(Q - 1) (a t^{N}-gauge away, absorbed by gamma/nu)
        qi = pow(Q - 1, p - 2, p)
        v = np.array([int(v[N - 1]) * ((pow(Q, N, p) - 1) * qi % p) % p for N in range(1, len(v) + 1)], dtype=np.int64)
    return v
tpow = lambda k: pow(t0, k % (p - 1), p)
Ns = np.arange(1, NJ + 1, dtype=np.int64)
def lst(name, default):
    if name not in args: return default
    v = args[args.index(name) + 1]
    if '..' in v: a, b = v.split('..'); return list(range(int(a), int(b) + 1))
    return [int(x) for x in v.split(',')]
KAPPAS = lst('--kappas', [1, 2, 4, -1, -2, -4]); MUS = lst('--mus', [1, 2, 4]); SS = lst('--ss', [1, -1])
BETAS = lst('--betas', list(range(-6, 7))); GAMMAS = lst('--gammas', list(range(-6, 7)))
MIRRORS = [False, True] if '--nomirror' not in args else [False]
hits = []
combos = 0
for kappa in KAPPAS:
    Q = tpow(kappa)
    for mirror in MIRRORS:
        J = Jvals(pow(Q, p - 2, p) if mirror else Q)
        for mu in MUS:
            Mfac = {}
            for s in SS:
                for nu in lst('--nus', [0, mu, -mu, 2 * mu, -2 * mu]):
                    for e1, e2 in itertools.product((1, -1), (1, -1)):
                        for beta in BETAS:
                            Mv = (e1 * tpow(beta) * np.array([tpow(mu * int(N)) for N in Ns])) % p     # M(N)
                            for gamma in GAMMAS:
                                combos += 1
                                Lv = (e2 * tpow(gamma) * np.array([tpow(nu * int(N)) for N in Ns])) % p   # L factor at N
                                # (L^b f)(N) for the needed b: build shifted sequences
                                bs = sorted({b for e in elements for a, b in e}); amin = min(a for e in elements for a, b in e)
                                bmin, bmax = min(bs), max(bs)
                                # valid N range: N + b s in [1, NJ] for all b in [bmin, bmax]
                                lo = max(1, 1 - min(bmin * s, bmax * s)); hi = min(NJ, NJ - max(bmin * s, bmax * s))
                                if hi - lo < 6: continue
                                idx = np.arange(lo, hi + 1) - 1
                                def Lpow(b):
                                    """(L^b J)(N) for N in idx (array)"""
                                    out = J[idx + b * s].copy()
                                    if b >= 0:
                                        for i in range(b): out = (out * Lv[idx + i * s]) % p
                                    else:
                                        for i in range(1, -b + 1): out = (out * pow_arr(Lv[idx - i * s])) % p
                                    return out
                                def pow_arr(x):
                                    return np.array([pow(int(v), p - 2, p) for v in x], dtype=np.int64)
                                Lcache = {b: Lpow(b) for b in bs}
                                Mn = Mv[idx]
                                Mpow = {}
                                def Mp(a):
                                    if a not in Mpow: Mpow[a] = np.array([pow(int(v), a % (p - 1), p) for v in Mn], dtype=np.int64)
                                    return Mpow[a]
                                seqs = []
                                for e in elements:
                                    acc = np.zeros(len(idx), dtype=np.int64)
                                    for (a, b), c in e.items():
                                        if ORDER == 'ML': acc = (acc + c * ((Mp(a) * Lcache[b]) % p)) % p
                                        else:
                                            Msh = np.array([pow(int(v), a % (p - 1), p) for v in Mv[idx + b * s]], dtype=np.int64)
                                            acc = (acc + c * ((Msh * Lcache[b]) % p)) % p
                                    seqs.append(acc)
                                zero = all(not sq.any() for sq in seqs)
                                geo = all((not sq.any()) or (sq.all() and len(set(((sq[1:] * pow_arr(sq[:-1])) % p).tolist())) == 1) for sq in seqs)
                                # left cofactor L*alpha(M) + beta(M): columns M^i (PJ)(N+s)*Lv(N), M^i (PJ)(N)
                                cof = True
                                for sq in seqs:
                                    if not sq.any(): continue
                                    cols = []
                                    n = len(idx) - 1
                                    shifted = (sq[1:] * Lv[idx[:-1]]) % p if s == 1 else (sq[:-1] * Lv[idx[1:]]) % p
                                    base = sq[:-1] if s == 1 else sq[1:]
                                    Mm = Mn[:-1] if s == 1 else Mn[1:]
                                    for i in range(D0 + 1):
                                        Mi = np.array([pow(int(v), 2 * i, p) for v in Mm], dtype=np.int64)
                                        cols.append((Mi * shifted) % p); cols.append((Mi * base) % p)
                                    A = np.stack(cols, axis=1)
                                    if A.shape[0] < A.shape[1] + 2: cof = False; break
                                    R, piv = rref_mod(A, p)
                                    if len(piv) == A.shape[1]: cof = False; break
                                if zero or geo or cof:
                                    hits.append((kappa, mirror, mu, s, nu, e1, e2, beta, gamma, zero, geo, cof))
print("unnorm", UNNORM, "order", ORDER, "D0", D0, "combos tested:", combos, "hits:", len(hits))
for h in hits[:40]: print("  q=t^%d mirror=%s M=%d*t^%d*t^(%dN) L=%d*t^%d*t^(%dN)*shift(%+d): zero=%s geometric=%s cofactor=%s" % (h[0], h[1], h[5], h[7], h[2], h[6], h[8], h[4], h[3], h[9], h[10], h[11]))
