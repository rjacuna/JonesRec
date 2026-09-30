"""Data preparation for the 8_11 Lean data layer (L3, L4, L6).  sage -python prep.py

Outputs prep.pkl with: rows (Ahat cells), R, D, c0, c1 (integer lists, constant term first), K (Kronecker exponent),
J2 (J_{N+1}(2) for N = 0..12, as (num, den)), the eps data e_b(M) (A1), and checks.
"""
import sys, os, json, time, pickle, collections
REPO = '/Users/drakezhard/Projects/JonesRec'
sys.path.insert(0, os.path.join(REPO, 'aj')); sys.path.insert(0, os.path.join(REPO, 'skein'))
os.chdir(REPO)
from sage.all import QQ, ZZ, PolynomialRing, load, gcd, lcm, GF, factor, prime_range
HERE = os.path.dirname(os.path.abspath(__file__))

t = time.time()
d = json.load(open('out/qholo/8_11_ahat.json'))
co = d['coefficients']
emin = min(e for b, j, e, c in co)
cells = collections.defaultdict(dict)
for b, j, e, c in co: cells[(b, j)][e] = c
r = max(b for b, j, e, c in co)
rows = []
for b in range(r + 1):
    js = sorted(j for (bb, j) in cells if bb == b)
    assert js == list(range(js[0], js[-1] + 1)), 'j not dense'
    rr = []
    for j in js:
        m = cells[(b, j)]; es = sorted(m)
        lst = [int(m.get(e, 0)) for e in range(es[0], es[-1] + 1)]
        assert lst[0] != 0 and lst[-1] != 0
        rr.append((es[0] - emin, lst))
    rows.append((js[0], rr))
print('rows ok, emin', emin, flush=True)

Zx = PolynomialRing(ZZ, 'x'); x = Zx.gen(); Qx = PolynomialRing(QQ, 'x'); K = Qx.fraction_field()
def rowpoly(row, y):
    jlo, rr = row
    return sum(ZZ(y) ** o * sum(ZZ(c) * ZZ(y) ** k for k, c in enumerate(l)) * x ** (jlo + j) for j, (o, l) in enumerate(rr))
A2 = [Zx(rowpoly(rows[b], 2)) for b in range(r + 1)]
A1 = [Zx(rowpoly(rows[b], 1)) for b in range(r + 1)]
# cross-check against the stored operator convention (coeffs_at: c * g^(e - emin) x^j)
chk = [Zx(0)] * (r + 1)
for b, j, e, c in co: chk[b] += ZZ(c) * ZZ(2) ** (e - emin) * x ** j
assert chk == A2
R = [Zx(c) for c in json.load(open(os.path.join(HERE, 'R_8_11_g2.json')))['R']]   # fixed normalisation (RData.lean)
n = len(R) - 1
sig = lambda p: p(2 * x)
x1 = K(A2[r]) / K(sig(R[n])); x0 = K(A2[0]) / K(R[0])
assert all(K(A2[i]) == x1 * K(sig(R[i - 1])) + x0 * K(R[i]) for i in range(1, r))
den = lcm(x0.denominator(), x1.denominator())          # monic, in Q[x]
D = Qx(den)
c0 = Qx(x0 * den); c1 = Qx(x1 * den)
m = lcm([a.denominator() for p in (D, c0, c1) for a in p.list()])
D, c0, c1 = [Zx(p * m) for p in (D, c0, c1)]
gg = gcd([a for p in (D, c0, c1) for a in p.list()])
D, c0, c1 = [p // gg for p in (D, c0, c1)]
Rm = lambda i: R[i] if 0 <= i <= n else Zx(0)
for i in range(r + 1):
    assert D * A2[i] == c0 * Rm(i) + c1 * sig(Rm(i - 1)), i
print('identities ok; deg D, c0, c1 =', D.degree(), c0.degree(), c1.degree(), flush=True)

def l1(p): return sum(abs(a) for a in p.list())
def linf(p): return max([abs(a) for a in p.list()] or [0])
B = 0
for i in range(r + 1):
    s2 = sig(Rm(i - 1))
    Bi = max(l1(D) * linf(A2[i]), l1(c0) * linf(Rm(i)) + l1(c1) * linf(s2))
    B = max(B, Bi)
Kx = int((2 * B).nbits()) + 1
print('B bits', B.nbits(), 'K', Kx, flush=True)

# windows: c0(2^N) != 0 for all N
v = c0.valuation(x); t0 = c0[v]
nu = 0
while t0 % 2 ** (nu + 1) == 0: nu += 1
print('c0 x-valuation', v, 'lowest coeff 2-adic valuation', nu, flush=True)
assert all(c0(2 ** N) != 0 for N in range(nu + 1))

# J values: f N = J_{N+1}; table N = 0..12
from qholo import load_J
J, _ = load_J('8_11')
J2 = [sum(QQ(c) * QQ(2) ** e for e, c in Jn.items()) for Jn in J]
print('J values', len(J2), flush=True)
s = J2
Ag = [sum(A2[b](QQ(2) ** k) * s[k + b] for b in range(r + 1)) for k in range(len(s) - r)]
print('Ahat_2 kills J pointwise on', len(Ag), 'windows:', all(a == 0 for a in Ag), flush=True)
v0 = sum(R[i](1) * s[i] for i in range(n + 1))
print('v(0) != 0:', v0 != 0, flush=True)
tbl = [(int(q.numerator()), int(q.denominator())) for q in s[:n + 1]]

pickle.dump({'emin': int(emin), 'rows': rows, 'R': [[int(a) for a in p.list()] for p in R],
             'D': [int(a) for a in D.list()], 'c0': [int(a) for a in c0.list()], 'c1': [int(a) for a in c1.list()],
             'K': Kx, 'c0_val': int(v), 'c0_nu': int(nu), 'tbl': tbl,
             'A1': [[int(a) for a in p.list()] for p in A1]}, open(os.path.join(HERE, 'prep.pkl'), 'wb'))
print('seconds', time.time() - t)
