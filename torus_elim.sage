#!/usr/bin/env sage
"""Brown–Jordan's localised quantum A-ideal by the staged torus elimination of
~/Projects/apoly/dimofte (solve-and-substitute, Euclid, linear ansatz, Plural last).

    sage torus_elim.sage out/KNOT.json [--threads last|first] [--order gY2,gY1] [--gf P T0]

The exported G-algebra (with inverse generators) is read into a quantum torus on
M, L, the skeletal Y_j (named gY_j so the engine treats them as the gammas) and
the thread monodromies r_i; the bulk relations generate the left ideal; every r_i
is specialised to its scalar the moment it commutes with all remaining Y's.
"""
import sys, json, time
sys.path.insert(0, '/Users/drakezhard/Projects/apoly')
from sage.all import *
from dimofte.qtorus import QTorus
import dimofte.eliminate as E

args = sys.argv[1:]
D = json.load(open(args[0]))
policy = args[args.index('--threads') + 1] if '--threads' in args else 'last'
order_names = args[args.index('--order') + 1].split(',') if '--order' in args else None
gf = (int(args[args.index('--gf') + 1]), int(args[args.index('--gf') + 2])) if '--gf' in args else None

bj = D['gens']
base = [g for g in bj if not (g.startswith('Mi') or g.startswith('Li') or g.startswith('ri') or g.startswith('Yi'))]
Ms = [g for g in base if g == 'M']; Ls = [g for g in base if g == 'L']
Ys = [g for g in base if g.startswith('Y')]; rs = [g for g in base if g.startswith('r')]
names = ['M', 'L'] + ['g' + y for y in Ys] + rs          # gammas never last (the engine prints names[k+1])
bjname = {'M': 'M', 'L': 'L'}; bjname.update({'g' + y: y for y in Ys}); bjname.update({r: r for r in rs})
inv = {'M': 'Mi', 'L': 'Li'}; inv.update({'g' + y: 'Yi' + y[1:] for y in Ys}); inv.update({r: 'ri' + r[1:] for r in rs})
n = len(names); pos = {nm: i for i, nm in enumerate(names)}

Sq = PolynomialRing(QQ, 'qrt2').fraction_field(); qq = Sq.gen()
def qexp(s):
    v = Sq(sage_eval(s, locals={'qrt2': qq}))
    assert v.numerator().is_monomial() and v.denominator().is_monomial(), s
    return v.numerator().degree() - v.denominator().degree()
Lam = matrix(QQ, n, n)
for r in D['relations']:
    a, b = r['g1'], r['g2']                     # a later than b in BJ order: a b = qrt2^k b a
    ta = [nm for nm in names if bjname[nm] == a]; tb = [nm for nm in names if bjname[nm] == b]
    if not ta or not tb: continue
    i, j = pos[ta[0]], pos[tb[0]]
    k = qexp(r['coeff'])
    Lam[i, j] = QQ(k) / 2; Lam[j, i] = -QQ(k) / 2
if gf is None:
    T = QTorus(Lam, names, q_den=2, root_order=2)
else:
    T = QTorus(Lam, names, q_den=2, root_order=2, t_value=gf[1], base_field=GF(gf[0]))
assert T.E == 2, T.E                            # q = t^2, t = qrt2
def coeffF(s):
    v = Sq(sage_eval(s, locals={'qrt2': qq}))
    if gf is None:
        return v.numerator()(T.t) / v.denominator()(T.t)
    Fp = GF(gf[0]); Rp = PolynomialRing(Fp, 'x'); num = Rp(v.numerator()); den = Rp(v.denominator())
    return num(T.t) / den(T.t)
def elt(terms):
    tot = T.zero()
    for t in terms:
        e = [0] * n
        for nm in names:
            e[pos[nm]] = t['mono'].get(bjname[nm], 0) - t['mono'].get(inv[nm], 0)
        e = tuple(e)
        c = coeffF(t['coeff']) / to_ordered_bj(e)        # BJ-ordered monomial -> symmetric X^e
        tot = tot + T.monomial(e, c)
    return tot
# Brown-Jordan's monomials are ordered products in the order of D['gens'] (M, L, r_1, r_2, ..., Y_1, Y_2, ...), which is
# not the QTorus generator order (the Y's come before the r's there); the prefactor must use BJ's order.
bjorder = [g for g in D['gens'] if not (g.startswith('Mi') or g.startswith('Li') or g.startswith('ri') or g.startswith('Yi'))]
bjpos = {nm: bjorder.index(bjname[nm]) for nm in names}
def to_ordered_bj(e):
    s = QQ(0)
    for i in range(n):
        for j in range(n):
            if bjpos[names[i]] < bjpos[names[j]]: s += Lam[i, j] * e[i] * e[j]
    return T.q(-s / 2)
bulk = [elt(b) for b in D['bulk']]
# thread values
thread_val = {}
for t in D['threads']:
    mono = t[0]['mono']; c = coeffF(t[0]['coeff'])
    if len(mono) != 1: continue
    (g, e), = mono.items()
    if e != 1: continue
    name = 'r' + g[2:] if g.startswith('ri') else g
    val = c if g.startswith('ri') else 1 / c
    if name in thread_val and thread_val[name] != val:
        print("  note: %s gets %s and %s; policy %s" % (name, thread_val[name], val, policy))
        if policy == 'first': continue
    thread_val[name] = val
print("knot %s: %d tetrahedra; torus generators %s; thread values %s" % (D['knot'], D['num_tet'], names, {k: str(v) for k, v in thread_val.items()}))
gidx = E.gamma_indices(T)
state = {'gone': set(), 'subbed': set()}
def subs_one(g, j):
    state['gone'].add(gidx[j])
    for r in rs:
        kr = pos[r]
        if kr in state['subbed'] or r not in thread_val: continue
        if all(Lam[kr, ky] == 0 for ky in gidx if ky not in state['gone']):
            g = g.subs_gen(kr, thread_val[r])
            if r not in state['printed'] if 'printed' in state else True:
                state.setdefault('printed', set()).add(r)
                print("  substituted %s -> %s" % (r, thread_val[r]))
    return g
# note: subs_one is called per element; mark substituted r's only after a full stage
class Subs(object):
    def __init__(self): self.gone = set(); self.done = set()
    def __call__(self, g, j):
        if gidx[j] in self.gone:          # the engine restarted with another gamma order: start afresh
            self.gone = set(); self.done = set(); print("  (new elimination order)")
        self.gone.add(gidx[j])
        for r in rs:
            kr = pos[r]
            if r not in thread_val: continue
            if all(Lam[kr, ky] == 0 for ky in gidx if ky not in self.gone):
                g = g.subs_gen(kr, thread_val[r])
                if r not in self.done:
                    self.done.add(r); print("  substituting %s -> %s from now on" % (r, thread_val[r]))
        return g
subs = Subs()
order = [pos[nm] for nm in order_names] if order_names else None
t0 = time.time()
if '--dump-after' in args:
    # run the cheap engines for the first k gammas only, dump the remaining ideal generators
    k = int(args[args.index('--dump-after') + 1])
    od = order if order else sorted(gidx, key=lambda kk: max(a[kk] for g in bulk for a in g.d) - min(a[kk] for g in bulk for a in g.d))
    gens_now = list(bulk)
    for kk in od[:k]:
        got = E.eliminate_by_substitution(T, gens_now, kk, pool=[], verbose=True)
        if got is None:
            eu, red = E.eliminate_euclid(T, gens_now, kk, pool=[], budget=20.0, verbose=True)
            if not eu: raise SystemExit("stage for %s needs a heavy engine; dump aborted" % names[kk])
            gens_now = eu
        else:
            gens_now = got[0]
        j = [i for i, c in enumerate(gidx) if c == kk][0]
        gens_now = [subs(g, j) for g in gens_now]
    dump = {'names': names, 'Lam': [[str(x) for x in row] for row in Lam.rows()], 'remaining_gammas': [names[kk] for kk in od[k:]],
            'gens': [[{'e': [int(x) for x in a], 'c': str(g.d[a] * T.to_ordered(a))} for a in sorted(g.d)] for g in gens_now]}
    json.dump(dump, open(args[0].replace('.json', '_stage%d.json' % k), 'w'))
    print("dumped %d generators after %d stages to %s" % (len(gens_now), k, args[0].replace('.json', '_stage%d.json' % k)))
    raise SystemExit
out = E.eliminate_staged(T, bulk, subs, order=order, invert='none', verbose=True)
print("staged elimination done in %.1f s; %d elements" % (time.time() - t0, len(out)))
# print in ordered form, and the classical limits
R = PolynomialRing(QQ, 'M,L'); Mv, Lv = R.gens()
refA = None
try:
    refA = R(sage_eval(D['ref_A'].replace('^', '**'), locals={'M': Mv, 'L': Lv}))
except Exception:
    pass
for g in out:
    if any(a[k] for a in g.d for k in range(2, n)):
        print("  (element still involves", [names[k] for k in range(2, n) if any(a[k] for a in g.d)], ")")
    mn = [min(a[k] for a in g.d) for k in range(n)]
    parts = []
    for a in sorted(g.d):
        c = g.d[a] * T.to_ordered(a)
        parts.append("(%s)*M^%d*L^%d" % (c, a[0], a[1]))
    print("ELEMENT:", " + ".join(parts))
    if gf is None:
        for s in (-1, 1):
            poly = R(0)
            for a in g.d:
                c = g.d[a] * T.to_ordered(a)
                cv = QQ(c.numerator()(s) / c.denominator()(s))
                poly += cv * Mv ** (a[0] - mn[0]) * Lv ** (a[1] - mn[1])
            print("   q^(1/2) = %2d: %s %s" % (s, factor(poly) if poly != 0 else 0, "| divisible by A_K" if refA is not None and poly != 0 and refA.divides(poly) else ""))
