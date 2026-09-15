#!/usr/bin/env sage
"""Module first, ideal second: the localised Brown-Jordan module A'/I' (threads specialised in normal order) as a
left module via a left Groebner basis in a DEGREE ordering (Plural std, no elimination ordering), then the quantum
A-ideal as the kernel of C_q[M^±, L] -> A'/I' on a box of monomials M^a L^b by linear algebra over GF(p) (q = t0).
    sage module_first.sage out/KNOT.json [--p P --t0 T0] [--abox A --bbox B] [--order degrevlex|deglex]"""
import sys, json, time, re
from sage.all import *
args = sys.argv[1:]; D = json.load(open(args[0]))
def opt(name, default, typ=int): return typ(args[args.index(name) + 1]) if name in args else default
p = opt('--p', 8388593); t0 = opt('--t0', 5); ABOX = opt('--abox', 12); BBOX = opt('--bbox', 6); ORDER = opt('--order', 'degrevlex', str)
F = GF(p); tau = F(t0)
base = [g for g in D['gens'] if not (g.startswith('Mi') or g.startswith('Li') or g.startswith('ri') or g.startswith('Yi'))]
inv = {g: ('Mi' if g == 'M' else 'Li' if g == 'L' else 'ri' + g[1:] if g.startswith('r') else 'Yi' + g[1:]) for g in base}
Sq = PolynomialRing(QQ, 'qrt2').fraction_field(); qq = Sq.gen()
def qexp(s):
    v = Sq(sage_eval(s, locals={'qrt2': qq})); return v.numerator().degree() - v.denominator().degree()
def coeff(s):
    v = Sq(sage_eval(s, locals={'qrt2': qq})); num, den = v.numerator(), v.denominator()
    pe = lambda poly: sum(F(int(c)) * tau ** i for i, c in enumerate(poly.list()))
    return pe(num) / pe(den)
Lam = {(a, b): 0 for a in base for b in base}
for r in D['relations']:
    a, b = r['g1'], r['g2']
    if a in Lam and (a, b) in Lam: Lam[(a, b)] = qexp(r['coeff']); Lam[(b, a)] = -qexp(r['coeff'])
# thread exponents
kap = {}; kap_all = {}
for th in D['threads']:
    if len(th[0]['mono']) != 1: continue
    (g, e), = th[0]['mono'].items()
    if e != 1: continue
    k = qexp(th[0]['coeff']); name = 'r' + g[2:] if g.startswith('ri') else g
    val = k if g.startswith('ri') else -k
    kap_all.setdefault(name, []).append(val); kap.setdefault(name, val)
for a in args:
    if a.startswith('--kappa'):
        for kv in args[args.index(a) + 1].split(','): nm, v = kv.split('='); kap[nm] = int(v)
print("thread values seen:", kap_all, "-> using", kap)
keep = [g for g in base if not g.startswith('r')]          # M, L, Y_j  (threads become scalars)
YORDER = opt('--yorder', None, str)                        # e.g. Y3,Y1,Y2 : order of the skeletal variables in the ring
if YORDER:
    ys = YORDER.split(','); keep = [g for g in keep if not g.startswith('Y')] + ys
    assert sorted(ys) == sorted(g for g in base if g.startswith('Y')), ys
var = []                                                  # (name, base generator, sign)
for g in keep: var += [(g, g, 1), (inv[g], g, -1)]
names = [v[0] for v in var]
FA = FreeAlgebra(F, len(names), names); fg = dict(zip(names, FA.gens()))
rels = {}
for i in range(len(var)):
    for j in range(i + 1, len(var)):
        (nv, gv, sv), (nw, gw, sw) = var[i], var[j]
        e = Lam[(gw, gv)] * sw * sv                      # later * earlier = tau^e earlier * later
        if e: rels[fg[nw] * fg[nv]] = tau ** e * fg[nv] * fg[nw]
A = FA.g_algebra(rels, order=ORDER); ag = dict(zip(names, A.gens()))
def monomial(mono):
    """BJ-ordered monomial -> element of A (threads -> scalars); exponents from the JSON monomial dict"""
    m = A.one()
    for g in base:
        e = mono.get(g, 0) - mono.get(inv[g], 0)
        if e == 0: continue
        if g.startswith('r'): m = m * tau ** (kap[g] * e)
        else: m = m * (ag[g] ** e if e > 0 else ag[inv[g]] ** (-e))
    return m
gens = [sum(coeff(t['coeff']) * monomial(t['mono']) for t in b) for b in D['bulk']]
gens += [ag[g] * ag[inv[g]] - 1 for g in keep]
print("knot %s: variables %s, %d generators (%d bulk + %d inverse relations), order %s, p=%d tau=%d, threads %s" % (D['knot'], names, len(gens), len(D['bulk']), len(keep), ORDER, p, t0, kap), flush=True)
I = A.ideal(gens)
t1 = time.time(); GB = I.std(); dt = time.time() - t1
lms = [g.lm() for g in GB.gens()]
print("left GB: %d elements in %.1f s; leading monomials involve M/Mi: %d of %d; sizes %s" % (len(GB.gens()), dt,
      sum(1 for m in lms if any(str(m).count(v) for v in ('M', 'Mi'))), len(lms), sorted(len(g.monomials()) for g in GB.gens())[:12]), flush=True)
print("  leading monomials:", [str(m) for m in lms][:14])
# annihilator on the box: normal forms of M^a L^b
def nf(f):
    try: return f.reduce(GB)
    except Exception: return GB.reduce(f)
box = [(a, b) for b in range(0, BBOX + 1) for a in range(-ABOX, ABOX + 1)]
t2 = time.time(); nfs = {}
for (a, b) in box:
    m = (ag['M'] ** a if a >= 0 else ag['Mi'] ** (-a)) * ag['L'] ** b
    nfs[(a, b)] = nf(m).dict()
keys = sorted({k for d in nfs.values() for k in d})
print("normal forms of %d box monomials in %.1f s; %d standard monomials appear" % (len(box), time.time() - t2, len(keys)), flush=True)
Mx = matrix(F, [[nfs[ab].get(k, 0) for k in keys] for ab in box])
K = Mx.left_kernel()
print("kernel (elements of the ideal supported on the box): dim %d" % K.dimension())
els = []
for v in K.basis():
    E = {box[i]: int(v[i]) for i in range(len(box)) if v[i]}
    els.append(E)
els.sort(key=len)
for E in els[:6]:
    print("  element: %d terms, L-powers %s, M-powers %s" % (len(E), sorted({b for a, b in E}), sorted({a for a, b in E})))
OUT = opt('--out', 'out/%s_modfirst.json' % D['knot'], str)
json.dump([{'%d,%d' % k: v for k, v in E.items()} for E in els[:10]], open(OUT, 'w'))
print("total %.1f s" % (time.time() - t1))
