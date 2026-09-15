"""Fast J-coordinates test of Brown-Jordan elements (dicts (a,b)->coeff mod p, monomials M^a L^b, L M = tau^2 M L):
E * h applied to J/[N] must be an exponential sum in M for some (mirror, mscale, e2, gamma) and a small right factor h.
    sage -python jtest.py ELEMENTS.json KNOT_cjones.json [--p P --t0 T0] [--nel K]"""
import sys, os, json
sys.path.insert(0, os.path.dirname(__file__))
import jcoords
def hpoly(factors, p, t0):
    tpow = lambda k: pow(t0, k % (p - 1), p); h = {0: 1}
    for a, b in factors:
        new = {}
        for k, v in h.items():
            new[k] = (new.get(k, 0) + v) % p; new[k + b] = (new.get(k + b, 0) - v * tpow(a)) % p
        h = {k: v for k, v in new.items() if v}
    return h
def mulE_h(E, h, p, t0):
    tpow = lambda k: pow(t0, k % (p - 1), p); out = {}
    for (a, l), c in E.items():
        for b, d in h.items():
            k = (a + b, l); out[k] = (out.get(k, 0) + c * d * tpow(2 * l * b)) % p
    return {k: v for k, v in out.items() if v}
FACTORS = [()] + [((a, b),) for b in (2, 4) for a in range(-16, 17, 2)] + [((a, 2), (c, 4)) for a in (0, 4, 8) for c in range(-16, 17, 4)]
def jtest(E, seqs, p, t0, gammas=range(-14, 15), kmin=-24, kmax=48):
    """seqs: {kappa: J/[N] sequence}; returns list of hits (terms, kappa, mscale, factors, e2, gamma)"""
    hits = []
    for kappa, seq in seqs.items():
        for mscale in (2, -2):
            for fac in FACTORS:
                Eh = mulE_h(E, hpoly(fac, p, t0), p, t0)
                for e2 in (1, -1):
                    for gamma in gammas:
                        nt = jcoords.poly_in_x(jcoords.apply(Eh, seq, e2, gamma, mscale=mscale, p=p, t0=t0), kmin=kmin, kmax=kmax, p=p, t0=t0, kappa=2)
                        if nt is not None: hits.append((nt, kappa, mscale, fac, e2, gamma))
                if len(hits) >= 3: return sorted(hits)
    return sorted(hits)
if __name__ == '__main__':
    args = sys.argv[1:]; epath, jpath = args[0], args[1]
    def opt(name, default, typ=int): return typ(args[args.index(name) + 1]) if name in args else default
    p = opt('--p', 8388593); t0 = opt('--t0', 5); NEL = opt('--nel', 2)
    els = [{tuple(int(x) for x in k.split(',')): v % p for k, v in E.items()} for E in json.load(open(epath))][:NEL]
    seqs = {k: jcoords.jseq(jpath, p=p, t0=t0, unnorm=False, kappa=k) for k in (4, -4)}
    for i, E in enumerate(els):
        print("element %d (%d terms): hits %s" % (i, len(E), jtest(E, seqs, p, t0)[:3]), flush=True)
