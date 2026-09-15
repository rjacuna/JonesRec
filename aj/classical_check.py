"""Classical check of an exported Brown-Jordan ideal: commutative elimination of the skeletal variables at q^{1/4} = tau in {1,-1}
with thread signs s_i in {+1,-1}; compare the eliminant with ref_A up to monomials, scalars and the 16 symmetry variants.
    sage -python classical_check.py out/KNOT.json [--tau 1|-1]"""
import sys, json, itertools
from sage.all import QQ, PolynomialRing, ideal, factor, sage_eval
D = json.load(open(sys.argv[1])); tau = int(sys.argv[sys.argv.index('--tau') + 1]) if '--tau' in sys.argv else -1
Sq = PolynomialRing(QQ, 'qrt2').fraction_field(); qq = Sq.gen()
def qexp(s):
    v = Sq(sage_eval(s, locals={'qrt2': qq})); return v.numerator().degree() - v.denominator().degree()
base = [g for g in D['gens'] if not (g.startswith('Mi') or g.startswith('Li') or g.startswith('ri') or g.startswith('Yi'))]
Ys = [g for g in base if g.startswith('Y')]; rs = [g for g in base if g.startswith('r')]
names = Ys + ['Yi' + y[1:] for y in Ys] + ['M', 'Mi', 'L', 'Li']
P = PolynomialRing(QQ, names, order='lex'); var = dict(zip(names, P.gens()))
RA = PolynomialRing(QQ, 'M,L'); Mv, Lv = RA.gens()
ref = RA(eval(D['ref_A'].replace('^', '**'), {'M': Mv, 'L': Lv}))
def normd(f):
    d = {(int(e[0]), int(e[1])): QQ(c) for e, c in f.dict().items()}; ks = sorted(d); k0 = ks[0]; c0 = d[k0]
    return {(a - k0[0], b - k0[1]): d[(a, b)] / c0 for (a, b) in d}
def ref_variant(sm, sl, em, el):
    d = {(int(e[0]), int(e[1])): QQ(c) for e, c in ref.dict().items()}
    return {(sm * a, sl * b): c * em ** a * el ** b for (a, b), c in d.items()}
def normdd(d):
    ks = sorted(d); k0 = ks[0]; c0 = d[k0]; return {(a - k0[0], b - k0[1]): d[(a, b)] / c0 for (a, b) in d}
for signs in itertools.product((1, -1), repeat=len(rs)):
    sgn = dict(zip(rs, signs)); gens = []
    for b in D['bulk']:
        f = 0
        for t in b:
            c = QQ(tau) ** qexp(t['coeff']); mono = 1
            for g, e in t['mono'].items():
                if g.startswith('ri'): c *= QQ(sgn['r' + g[2:]]) ** e
                elif g.startswith('r'): c *= QQ(sgn[g]) ** e
                else: mono *= var[g] ** e
            f += c * mono
        gens.append(f)
    gens += [var[y] * var['Yi' + y[1:]] - 1 for y in Ys] + [var['M'] * var['Mi'] - 1, var['L'] * var['Li'] - 1]
    J = ideal(gens).elimination_ideal([var[y] for y in Ys] + [var['Yi' + y[1:]] for y in Ys])
    found = None
    for g in J.gens():
        # to (M, L) Laurent: substitute Mi -> M^-1 via clearing: multiply by M^k L^k
        gd = {}
        for e, c in g.dict().items():
            a = int(e[names.index('M')]) - int(e[names.index('Mi')]); bb = int(e[names.index('L')]) - int(e[names.index('Li')])
            gd[(a, bb)] = gd.get((a, bb), 0) + QQ(c)
        gd = {k: v for k, v in gd.items() if v}
        if not gd or len(gd) < 3: continue
        for sm, sl, em, el in itertools.product((1, -1), repeat=4):
            if normdd(gd) == normdd(ref_variant(sm, sl, em, el)): found = (sm, sl, em, el); break
        if found: break
    print("tau=%d thread signs %s: eliminant terms %s; matches ref_A variant: %s" % (tau, sgn, [len(g.dict()) for g in J.gens()], found), flush=True)
