"""Export the operator stored in the Jones Recurrence cache as integer 'coefficients' [b, j, e, c] (rec_a.py format), so
that pmbasis.py outputs can be checked against it with compare_modp.py:  sage -python aj/stored_to_json.py 5_1 out/5_1_stored.json"""
import sys, json, sqlite3
from sage.all import LaurentPolynomialRing, PolynomialRing, QQ, sage_eval, ZZ, lcm
knot, out = sys.argv[1], sys.argv[2]
con = sqlite3.connect('/Users/drakezhard/Projects/apoly/Jones Recurrence/jones_cache.db')
s = con.execute("select operator from knot_recurrences where knot=? and kind='A'", (knot,)).fetchone()[0]
Rq = LaurentPolynomialRing(QQ, 'q'); q = Rq.gen(); R2 = PolynomialRing(Rq, 'qN'); qN = R2.gen(); R3 = PolynomialRing(R2, 'QqN'); QqN = R3.gen()
T = R3(sage_eval(s.replace('^', '**'), locals={'q': q, 'qN': qN, 'QqN': QqN}))
d = {}
for b, Pb in enumerate(T.list()):
    for j, cq in enumerate(R2(Pb).list()):
        for e, c in Rq(cq).dict().items():
            if c: d[(b, j, int(e))] = QQ(c)
den = lcm([v.denominator() for v in d.values()])
json.dump({'knot': knot, 'coefficients': [[b, j, e, int(v * den)] for (b, j, e), v in sorted(d.items())]}, open(out, 'w'))
print("%s: order %d, qN-degree %d, %d terms -> %s" % (knot, T.degree(), max(j for (_, j, _) in d), len(d), out))
