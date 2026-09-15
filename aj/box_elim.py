"""Independent box-ansatz elimination of the skeletal generators in a Brown-Jordan ideal, in the ordered-monomial
torus (BJ generator order), mod p at tau = t0: find left cofactors a_i (monomials in a box) with sum a_i B_i free of Y,
then specialise the threads r_i -> tau^kappa_i (legal in normal order, r left of Y), and test the results in J-coordinates.
    sage -python box_elim.py out/KNOT.json KNOT_cjones.json [--box mb lb rb yb] [--p P --t0 T0]"""
import sys, json, itertools, os, re
sys.path.insert(0, os.path.dirname(__file__))
from sage.all import GF, matrix, vector, PolynomialRing, QQ, sage_eval
import jcoords
args = sys.argv[1:]; D = json.load(open(args[0])); jpath = args[1]
def opt(name, default, typ=int):
    return typ(args[args.index(name) + 1]) if name in args else default
p = opt('--p', 8388593); t0 = opt('--t0', 5); F = GF(p)
box = [int(x) for x in args[args.index('--box') + 1:args.index('--box') + 5]] if '--box' in args else [4, 2, 3, 2]
base = [g for g in D['gens'] if not (g.startswith('Mi') or g.startswith('Li') or g.startswith('ri') or g.startswith('Yi'))]
n = len(base); pos = {g: i for i, g in enumerate(base)}
inv = {g: ('Mi' if g == 'M' else 'Li' if g == 'L' else 'ri' + g[1:] if g.startswith('r') else 'Yi' + g[1:]) for g in base}
Sq = PolynomialRing(QQ, 'qrt2').fraction_field(); qq = Sq.gen()
def qexp(s):
    v = Sq(sage_eval(s, locals={'qrt2': qq})); return v.numerator().degree() - v.denominator().degree()
Lam = [[0] * n for _ in range(n)]
for r in D['relations']:
    a, b = r['g1'], r['g2']
    if a in pos and b in pos: Lam[pos[a]][pos[b]] = qexp(r['coeff']); Lam[pos[b]][pos[a]] = -qexp(r['coeff'])
tpow = lambda k: pow(t0, k % (p - 1), p)
def coeff(s):
    v = Sq(sage_eval(s, locals={'qrt2': qq})); num, den = v.numerator(), v.denominator()
    pe = lambda poly: sum(int(c) * tpow(i) for i, c in enumerate(poly.list())) % p
    return pe(num) * pow(pe(den), p - 2, p) % p
def elt(terms):
    out = {}
    for tm in terms:
        e = [0] * n
        for g in base: e[pos[g]] = tm['mono'].get(g, 0) - tm['mono'].get(inv[g], 0)
        out[tuple(e)] = (out.get(tuple(e), 0) + coeff(tm['coeff'])) % p
    return out
def mul(A, B):
    out = {}
    for e1, c1 in A.items():
        for e2, c2 in B.items():
            E = sum(Lam[i][j] * e1[i] * e2[j] for i in range(n) for j in range(i))
            k = tuple(a + b for a, b in zip(e1, e2)); out[k] = (out.get(k, 0) + c1 * c2 * tpow(E)) % p
    return out
bulk = [elt(b) for b in D['bulk']]
Ys = [pos[g] for g in base if g.startswith('Y')]; rs = [pos[g] for g in base if g.startswith('r')]
thread = {}
for th in D['threads']:
    (g, e), = th[0]['mono'].items(); k = qexp(th[0]['coeff'])
    name = 'r' + g[2:] if g.startswith('ri') else g
    thread.setdefault(name, set()).add(k if g.startswith('ri') else -k)
print("knot %s: generators %s, bulk relations %d, thread exponents %s, p=%d t0=%d, box %s" % (D['knot'], base, len(bulk), thread, p, t0, box))
mb, lb, rb, yb = box
ranges = [range(-mb, mb + 1), range(-lb, lb + 1)] + [range(-rb, rb + 1)] * len(rs) + [range(-yb, yb + 1)] * len(Ys)
monos = list(itertools.product(*ranges))
cols = []   # each column: (product dict) for unknown (i, mono)
for i, B in enumerate(bulk):
    for m in monos: cols.append(mul({m: 1}, B))
ykeys = sorted({k for c in cols for k in c if any(k[y] for y in Ys)})
yidx = {k: i for i, k in enumerate(ykeys)}
print("unknowns %d, Y-equations %d" % (len(cols), len(ykeys)), flush=True)
A = matrix(F, len(ykeys), len(cols), sparse=True)
for j, c in enumerate(cols):
    for k, v in c.items():
        if k in yidx: A[yidx[k], j] = v
K = A.dense_matrix().right_kernel()
print("kernel dim", K.dimension(), flush=True)
free = []
for v in K.basis():
    tot = {}
    for j, c in enumerate(cols):
        if v[j] == 0: continue
        for k, val in c.items():
            if k not in yidx: tot[k] = (tot.get(k, 0) + int(v[j]) * val) % p
    tot = {k: c for k, c in tot.items() if c}
    if tot: free.append(tot)
print("Y-free elements found:", len(free))
# reduce to a basis over GF(p) of the span, prefer small supports
keys = sorted({k for f in free for k in f})
Mtx = matrix(F, [[f.get(k, 0) for k in keys] for f in free]).echelon_form()
basis = [{keys[j]: int(row[j]) for j in range(len(keys)) if row[j]} for row in Mtx.rows() if row]
basis.sort(key=len)
print("independent Y-free elements:", len(basis), "supports", [len(b) for b in basis[:8]])
# specialise threads (each r_i -> tau^kappa, take the first exponent listed) and drop the Y/r coordinates
kap = {pos[nm]: sorted(ks)[0] for nm, ks in thread.items()}
res = []
for b in basis[:6]:
    e2 = {}
    for k, c in b.items():
        fac = 1
        for ri in rs: fac = fac * tpow(kap[ri] * k[ri]) % p
        key = (k[0], k[1]); e2[key] = (e2.get(key, 0) + c * fac) % p
    e2 = {k: c for k, c in e2.items() if c}
    res.append(e2)
    print("  element with %d (M,L)-terms, L-powers %s, M-powers %s" % (len(e2), sorted({b for a, b in e2}), sorted({a for a, b in e2})[:6]))
# J-coordinates test: q = tau^4, M = tau^(2N), L = e2 tau^gamma shift(+1), unnormalised J
seq = jcoords.jseq(jpath, p=p, t0=t0, kappa=4)
KMIN = opt('--kmin', -24); KMAX = opt('--kmax', 40)
print('J-coordinates test: residual = sum c_k M^k, k in [%d, %d], M = tau^(2N); values up to N = %d' % (KMIN, KMAX, max(seq)))
for i, E in enumerate(res):
    hits = []
    for s2 in (1, -1):
        for gamma in range(-16, 17):
            try: nt = jcoords.poly_in_x(jcoords.apply(E, seq, s2, gamma, mscale=2, p=p, t0=t0), kmin=KMIN, kmax=KMAX, p=p, t0=t0, kappa=2)
            except ValueError as ex: nt = None; print("  (", ex, ")"); break
            if nt is not None: hits.append((nt, s2, gamma))
    print("  element %d: J-coordinates hits (terms, e2, gamma): %s" % (i, sorted(hits)[:4]))
json.dump([{'%d,%d' % k: int(v) for k, v in E.items()} for E in res], open('out/%s_boxelim.json' % D['knot'], 'w'))
