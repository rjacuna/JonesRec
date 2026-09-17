"""Compare two integer operators ('coefficients' [b, j, e, c] files) up to sign, q-unit, qN-unit and content:
    sage -python aj/compare_int.py A.json B.json"""
import sys, json
from math import gcd
def norm(path):
    d = {(b, j, e): c for b, j, e, c in json.load(open(path))['coefficients']}
    g = 0
    for v in d.values(): g = gcd(g, abs(v))
    e0 = min(e for (_, _, e) in d); j0 = min(j for (_, j, _) in d); d = {(b, j - j0, e - e0): v // g for (b, j, e), v in d.items()}
    s = 1 if d[min(d)] > 0 else -1; return {k: s * v for k, v in d.items()}
A, B = norm(sys.argv[1]), norm(sys.argv[2])
print("%s vs %s: terms %d / %d, identical up to units: %s" % (sys.argv[1], sys.argv[2], len(A), len(B), A == B))
