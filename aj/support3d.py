"""Print the 3D support of a stored operator: for each b, the q-range [e_lo, e_hi] per j; test whether e_lo, e_hi
along each b-row are convex/concave and how they relate to the tropical data (degrees of J)."""
import sys, sqlite3, re
from sage.all import LaurentPolynomialRing, PolynomialRing, QQ, ZZ, sage_eval, matrix, vector
con = sqlite3.connect('/Users/drakezhard/Projects/apoly/Jones Recurrence/jones_cache.db')
Rq = LaurentPolynomialRing(QQ, 'q'); q = Rq.gen()
R2 = PolynomialRing(Rq, 'qN'); qN = R2.gen()
R3 = PolynomialRing(R2, 'QqN'); QqN = R3.gen()
knot = sys.argv[1]
T = sage_eval(con.execute("select operator from knot_recurrences where knot=? and kind='A'", (knot,)).fetchone()[0].replace('^', '**'), locals={'q': q, 'qN': qN, 'QqN': QqN})
cells = {}
for b, Pb in enumerate(R3(T).list()):
    for j, cq in enumerate(R2(Pb).list()):
        es = [e for e, c in Rq(cq).dict().items() if c]
        if es: cells[(b, j)] = (min(es), max(es), len(es))
order = max(b for b, j in cells)
# degrees of J(N)/[N] from the cache
rows = con.execute("select n, value from jones where knot=? order by n", (knot,)).fetchall()
deg = {}
for n, v in rows:
    es = [int(x) for x in re.findall(r'q\^\(?(-?\d+)\)?', v)]
    if re.search(r'(^|[+-] )\d+( |$)', v.replace('*', ' ')): es.append(0)
    if es: deg[n] = (min(es), max(es))
Ns = sorted(deg)[-8:]
for nm, idx in (('min', 0), ('max', 1)):
    A = matrix(QQ, [(N * N, N, 1) for N in Ns]); y = vector(QQ, [deg[N][idx] for N in Ns])
    sol = (A.transpose() * A).solve_right(A.transpose() * y)
    print(knot, nm, 'deg of J/[N] ~ %s N^2 + %s N + %s' % tuple(sol), ' (from N=%d..%d)' % (Ns[0], Ns[-1]))
for b in range(order + 1):
    row = sorted((j, lo, hi, n) for (bb, j), (lo, hi, n) in cells.items() if bb == b)
    print('b=%d:' % b, ' '.join('j%d:[%d,%d]%s' % (j, lo, hi, '' if n == hi - lo + 1 else '(%d)' % n) for j, lo, hi, n in row))
