"""Compare a recovered operator (rec_a.py --out JSON) with the operator stored in the Jones Recurrence cache."""
import sys, json, sqlite3
from sage.all import LaurentPolynomialRing, PolynomialRing, QQ, sage_eval, ZZ, lcm, gcd
knot, path = sys.argv[1], sys.argv[2]
con = sqlite3.connect('/Users/drakezhard/Projects/apoly/Jones Recurrence/jones_cache.db')
s = con.execute("select operator from knot_recurrences where knot=? and kind='A'", (knot,)).fetchone()[0]
Rq = LaurentPolynomialRing(QQ, 'q'); q = Rq.gen()
R2 = PolynomialRing(Rq, 'qN'); qN = R2.gen()
# parse as a polynomial in QqN with coefficients in Rq[qN]: substitute QqN -> a fresh variable
R3 = PolynomialRing(R2, 'QqN'); QqN = R3.gen()
T = sage_eval(s.replace('^', '**'), locals={'q': q, 'qN': qN, 'QqN': QqN})
stored = {}
for b, Pb in enumerate(R3(T).list()):
    for j, cq in enumerate(R2(Pb).list()):
        for e, c in Rq(cq).dict().items():
            if c: stored[(b, j, e)] = QQ(c)
rec = {(i, j, e): ZZ(c) for i, j, e, c in json.load(open(path))['coefficients']}
# normalise both: clear denominators, divide by gcd, align by the q-exponent of the first cell, compare up to sign
def norm(d):
    den = lcm([v.denominator() for v in d.values()]); d = {k: ZZ(v * den) for k, v in d.items()}
    g = gcd(list(d.values())); d = {k: v // g for k, v in d.items()}
    emin = min(e for (_, _, e) in d); d = {(b, j, e - emin): v for (b, j, e), v in d.items()}
    first = d[min(d)]
    return {k: v * (1 if first > 0 else -1) for k, v in d.items()}
A, B = norm(stored), norm(rec)
print("stored: %d terms, recovered: %d terms, equal: %s" % (len(A), len(B), A == B))
if A != B:
    diff = {k: (A.get(k), B.get(k)) for k in set(A) | set(B) if A.get(k) != B.get(k)}
    print("differences (first 10):", list(diff.items())[:10])
