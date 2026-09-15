#!/usr/bin/env sage
"""One elimination stage in Singular/Plural, on a dumped torus ideal.
    sage plural_stage.sage out/KNOT_stageK.json [--gf P T0] [--order dp|lp]"""
import sys, json, time
from sage.all import *
args = sys.argv[1:]
D = json.load(open(args[0]))
gf = (int(args[args.index('--gf') + 1]), int(args[args.index('--gf') + 2])) if '--gf' in args else None
names = D['names']; n = len(names)
Lam = matrix(QQ, [[QQ(x) for x in row] for row in D['Lam']])
gam = D['remaining_gammas']
used = [i for i in range(n) if any(t['e'][i] for g in D['gens'] for t in g)]
keep = [names[i] for i in used]
print("variables actually present:", keep, "; eliminate", gam)
if gf is None:
    S = PolynomialRing(QQ, 't').fraction_field(); tt = S.gen()
    cf = lambda s: S(sage_eval(s, locals={'t': tt}))
else:
    p, t0 = gf; S = GF(p); Sq = PolynomialRing(GF(p), 't').fraction_field(); tq = Sq.gen()
    def cf(s):
        v = Sq(sage_eval(s, locals={'t': tq})); return v.numerator()(t0) / v.denominator()(t0)
q = lambda r: (tt ** int(2 * r)) if gf is None else S(t0) ** int(2 * r)
# put the eliminated variables first (elimination block order)
order_names = [g for g in keep if g in gam] + [g for g in keep if g not in gam]
F = FreeAlgebra(S, len(order_names), order_names); fg = dict(zip(order_names, F.gens()))
idx = {nm: names.index(nm) for nm in order_names}
rels = {}
for a in range(len(order_names)):
    for b in range(a + 1, len(order_names)):
        ga, gb = order_names[a], order_names[b]
        lam = Lam[idx[gb], idx[ga]]                      # gb ga = q^{Lam[gb,ga]} ga gb
        if lam != 0:
            rels[fg[gb] * fg[ga]] = q(lam) * fg[ga] * fg[gb]
A = F.g_algebra(rels)
ag = dict(zip(order_names, A.gens()))
gens = []
for g in D['gens']:
    mins = {nm: min(t['e'][idx[nm]] for t in g) for nm in order_names}
    el = A.zero()
    for t in g:
        m = A(cf(t['c']))
        # ordered monomial in the ORIGINAL order (M, L, gammas...): reorder to the new generator order costs q-factors;
        # do it by multiplying generators in the original order, letting Plural normal-order the product
        for nm in names:
            e = t['e'][names.index(nm)]
            if e:
                if nm not in ag: raise SystemExit("unexpected variable " + nm)
                m = m * ag[nm] ** int(e - mins[nm])   # shift exponents by the (positive) minimum: left-multiplication by a unit
        el += m
    gens.append(el)
print("G-algebra:", A)
I = A.ideal(gens)
t1 = time.time()
J = I.elimination_ideal([ag[g] for g in gam])
print("elimination of %s: %d -> %d generators, %.1f s" % (gam, I.ngens(), J.ngens(), time.time() - t1))
for g in J.gens()[:6]:
    print("  ", str(g)[:300])
