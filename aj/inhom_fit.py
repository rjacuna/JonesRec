"""Minimal inhomogeneous recurrence sum_{b=0}^{ORD} alpha_b(x) f(N+b) = beta(x), x = q0^N, for f = J/[N] (our data) or
f = [N]-unnormalised J (--unnorm, using (q^N-1)/(q-1)), mod p at q0 = t0^2; degrees in x up to D (smallest D with a solution).
Coefficients are printed as +-t^k when they are such monomials.   sage -python inhom_fit.py KNOT_cjones.json ORD [--unnorm] [--dmax D]"""
import sys, json, re
from sage.all import GF, matrix
args = sys.argv[1:]; path = args[0]; ORD = int(args[1]); UN = '--unnorm' in args
DMAX = int(args[args.index('--dmax') + 1]) if '--dmax' in args else 20
p = 2147483647; t0 = 5; q0 = t0 * t0 % p; F = GF(p)
data = json.load(open(path))['values']; NJ = max(int(k) for k in data)
def parse(s):
    d = {}
    for term in s.split(' + '):
        mm = re.match(r'^(-?\d+)\*q\^(-?\d+)$', term.strip())
        if mm: d[int(mm.group(2))] = int(mm.group(1))
        else: d[0] = int(term)
    return d
J = {N: sum(c * pow(q0, e % (p - 1), p) for e, c in parse(data[str(N)]['J_normalised_q']).items()) % p for N in range(1, NJ + 1)}
if UN:
    qi = pow(q0 - 1, p - 2, p); J = {N: J[N] * ((pow(q0, N, p) - 1) * qi % p) % p for N in J}
def dlog(c):
    c = int(c)
    for k in range(-120, 121):
        if pow(t0, k % (p - 1), p) == c: return "t^%d" % k
        if (-pow(t0, k % (p - 1), p)) % p == c: return "-t^%d" % k
    return str(c)
for D in range(0, DMAX + 1):
    rows = []
    for N in range(1, NJ - ORD + 1):
        x = pow(q0, N, p); xp = [pow(x, i, p) for i in range(D + 1)]
        row = []
        for b in range(ORD + 1): row += [J[N + b] * xp[i] % p for i in range(D + 1)]
        row += [(-xp[i]) % p for i in range(D + 1)]
        rows.append(row)
    if len(rows) < (ORD + 2) * (D + 1) + 2: print("not enough values for D =", D); break
    K = matrix(F, rows).right_kernel()
    if K.dimension() == 0: continue
    print("%s order %d %s: minimal x-degree D = %d, kernel dim %d" % (path, ORD, "unnormalised" if UN else "J/[N]", D, K.dimension()))
    v = K.basis()[0]
    for b in range(ORD + 1):
        print("  alpha_%d:" % b, [(i, dlog(v[b * (D + 1) + i])) for i in range(D + 1) if v[b * (D + 1) + i]])
    print("  beta   :", [(i, dlog(v[(ORD + 1) * (D + 1) + i])) for i in range(D + 1) if v[(ORD + 1) * (D + 1) + i]])
    break
