import time, sqlite3, sys
from recoupling import *
from sage.all import LaurentPolynomialRing, QQ
Rq = LaurentPolynomialRing(QQ, 'q'); qv = Rq.gen()
con = sqlite3.connect('/Users/drakezhard/Projects/apoly/Jones Recurrence/jones_cache.db')
cache = {N: Rq(v) for N, v in con.execute("select N, value from jones where knot='8_5'")}
word = [-1, 2, 2, 2, -1, 2, 2, 2]; m = 3
for N in range(2, 11):
    t0 = time.time(); J = coloured_jones_le(word, m, N); dt = time.time() - t0
    P = to_laurent(J / qint(N)); Pq = sum(c * qv ** (-e // 4) for e, c in P.dict().items())
    ref = cache.get(N); refm = sum(c * qv ** (-e) for e, c in ref.dict().items()) if ref is not None else None
    verdict = 'equal' if Pq == ref else ('mirror' if Pq == refm else 'DIFFERENT')
    print("8_5 N=%2d: %.1f s  vs cache: %s" % (N, dt, verdict), flush=True)
