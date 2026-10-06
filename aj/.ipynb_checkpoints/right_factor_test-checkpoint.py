"""Test Brown-Jordan elements E against J allowing a right content factor h(M) = prod (1 - tau^a M^b):
E*h applied to J/[N] (q = tau^4, M = tau^(2N), L = e2 tau^gamma shift) must be an exponential sum in M.
    sage -python right_factor_test.py ELEMENTS(.log | _boxelim.json) KNOT_cjones.json [--p P --t0 T0] [--nel K]"""
import sys, os, json, itertools
sys.path.insert(0, os.path.dirname(__file__))
import jcoords
args = sys.argv[1:]; epath, jpath = args[0], args[1]
def opt(name, default, typ=int): return typ(args[args.index(name) + 1]) if name in args else default
p = opt('--p', 8388593); t0 = opt('--t0', 5); NEL = opt('--nel', 3)
if epath.endswith('.json'):
    els = [{tuple(int(x) for x in k.split(',')): v % p for k, v in E.items()} for E in json.load(open(epath))]
else:
    els = jcoords.parse_elements(epath, p=p, t0=t0)
els = els[:NEL]
seq = jcoords.jseq(jpath, p=p, t0=t0, unnorm=False, kappa=4)      # J/[N] at q = tau^4
tpow = lambda k: pow(t0, k % (p - 1), p)
def mulE_h(E, h):
    """E * h with h = {(b): coeff} a polynomial in M (M^b), torus L M = tau^2 M L: L^l M^b = tau^{2 l b} M^b L^l"""
    out = {}
    for (a, l), c in E.items():
        for b, d in h.items():
            k = (a + b, l); out[k] = (out.get(k, 0) + c * d * tpow(2 * l * b)) % p
    return {k: v for k, v in out.items() if v}
def hpoly(factors):
    h = {0: 1}
    for a, b in factors:
        new = {}
        for k, v in h.items():
            new[k] = (new.get(k, 0) + v) % p; new[k + b] = (new.get(k + b, 0) - v * tpow(a)) % p
        h = {k: v for k, v in new.items() if v}
    return h
singles = [(a, b) for b in (1, 2, 3, 4) for a in range(-12, 13)]
cands = [()] + [(s,) for s in singles] + [(s1, s2) for i, s1 in enumerate(singles) for s2 in singles[i:]]
print("%d elements, %d candidate right factors, values up to N=%d" % (len(els), len(cands), max(seq)), flush=True)
for i, E in enumerate(els):
    hits = []
    for fac in cands:
        Eh = mulE_h(E, hpoly(fac))
        for e2 in (1, -1):
            for gamma in range(-14, 15):
                try: nt = jcoords.poly_in_x(jcoords.apply(Eh, seq, e2, gamma, mscale=2, p=p, t0=t0), kmin=-20, kmax=44, p=p, t0=t0, kappa=2)
                except ValueError as ex: print(ex); sys.exit()
                if nt is not None: hits.append((nt, fac, e2, gamma))
        if len(hits) > 6: break
    print("element %d: hits (terms, factors (a,b) meaning (1 - tau^a M^b), e2, gamma): %s" % (i, sorted(hits)[:6]), flush=True)
