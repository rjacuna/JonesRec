#!/usr/bin/env sage
"""Check the ELEMENT lines of a GF(p) run against the tabulated A-polynomial mod p.
    sage check_gf.sage out/KNOT.json out/RUN.log P"""
import sys, re, json
from sage.all import *
D = json.load(open(sys.argv[1])); p = int(sys.argv[3]); Fp = GF(p)
R = PolynomialRing(Fp, 'M,L'); Mv, Lv = R.gens()
refA = R(sage_eval(D['ref_A'].replace('^', '**'), locals={'M': Mv, 'L': Lv}))
print("A_K mod p:", refA)
for line in open(sys.argv[2]):
    if not line.startswith('ELEMENT:'): continue
    terms = re.findall(r'\(([-0-9/]+)\)\*M\^(-?\d+)\*L\^(-?\d+)', line)
    if not terms: continue
    mM = min(int(m) for _, m, _ in terms); mL = min(int(l) for _, _, l in terms)
    poly = sum(Fp(QQ(c)) * Mv ** (int(m) - mM) * Lv ** (int(l) - mL) for c, m, l in terms)
    q, r = poly.quo_rem(refA)
    print("element with %d terms, deg_L %d, deg_M %d: %s" % (len(terms), poly.degree(Lv), poly.degree(Mv),
          "A_K DIVIDES it; cofactor = %s" % factor(q) if r == 0 else "not divisible by A_K"))
