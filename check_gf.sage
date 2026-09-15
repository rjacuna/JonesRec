#!/usr/bin/env sage
"""Check the ELEMENT lines of a GF(p) run against the tabulated A-polynomial mod p.
    sage check_gf.sage out/KNOT.json out/RUN.log P"""
import sys, re, json
from sage.all import *
D = json.load(open(sys.argv[1])); p = int(sys.argv[3]); Fp = GF(p)
KM = PolynomialRing(Fp, 'M').fraction_field(); R = PolynomialRing(KM, 'L'); Mv = KM.gen(); Lv = R.gen()
refA = R(sage_eval(D['ref_A'].replace('^', '**'), locals={'M': Mv, 'L': Lv}))   # univariate in L over GF(p)(M): division is generic, not Singular
print("A_K mod p:", refA)
for line in open(sys.argv[2]):
    if not line.startswith('ELEMENT:'): continue
    terms = re.findall(r'\(([-0-9/]+)\)\*M\^(-?\d+)\*L\^(-?\d+)', line)
    if not terms: continue
    mM = min(int(m) for _, m, _ in terms); mL = min(int(l) for _, _, l in terms)
    poly = sum(Fp(QQ(c)) * Mv ** (int(m) - mM) * Lv ** (int(l) - mL) for c, m, l in terms)
    verdict = "not divisible by A_K in any of the 8 symmetric variants"
    for sM in (1, -1):
        for sL in (1, -1):
            for sgn in (1, -1):
                v = R(0)
                for e, c in refA.dict().items():
                    cM = KM(c)
                    cMv = cM(Mv ** sM) if sM == 1 else cM.numerator()(1 / Mv) / cM.denominator()(1 / Mv)
                    v += cMv * (sgn * Lv) ** (e if sL == 1 else 0) * (1 if sL == 1 else (sgn * Lv) ** (refA.degree() - e))
                # clear negative M-powers: multiply by a power of M
                dmin = min(cc.denominator().degree() for cc in v.list()) if v.list() else 0
                q, r = poly.quo_rem(v)
                if r == 0:
                    verdict = "A_K DIVIDES it (variant M^%d, %sL^%d); cofactor %s" % (sM, "-" if sgn < 0 else "", sL, q)
    print("element with %d terms, deg_L %d: %s" % (len(terms), poly.degree(), verdict))
