"""Calibrate the ansatz from the operators stored in the Jones Recurrence cache:
per knot, order, M-degree, the q-exponent band e(b,j) (fit e ~ S*j + I*b + O, spread),
and the classical limit q=1 factored against the A-polynomial (content)."""
import sys, sqlite3
from sage.all import LaurentPolynomialRing, PolynomialRing, QQ, ZZ, sage_eval, factor, matrix, vector, RDF, gcd
con = sqlite3.connect('/Users/drakezhard/Projects/apoly/Jones Recurrence/jones_cache.db')
Rq = LaurentPolynomialRing(QQ, 'q'); q = Rq.gen()
R2 = PolynomialRing(Rq, 'qN'); qN = R2.gen()
R3 = PolynomialRing(R2, 'QqN'); QqN = R3.gen()
RML = PolynomialRing(QQ, 'M,L'); M, L = RML.gens()
knots = sys.argv[1:] or ['3_1', '4_1', '5_1', '5_2', '6_1', '6_2', '6_3', '7_2', '8_1']
for knot in knots:
    row = con.execute("select operator from knot_recurrences where knot=? and kind='A'", (knot,)).fetchone()
    if not row: print(knot, 'no stored A'); continue
    T = sage_eval(row[0].replace('^', '**'), locals={'q': q, 'qN': qN, 'QqN': QqN})
    cells = {}
    for b, Pb in enumerate(R3(T).list()):
        for j, cq in enumerate(R2(Pb).list()):
            es = [e for e, c in Rq(cq).dict().items() if c]
            if es: cells[(b, j)] = (min(es), max(es), len(es))
    order = max(b for b, j in cells); mdeg = max(j for b, j in cells)
    # least squares e_mid ~ S*j + I*b + O
    rows = [(j, b, 1) for (b, j) in cells]; mids = [(lo + hi) / 2 for (lo, hi, n) in cells.values()]
    A = matrix(RDF, rows); y = vector(RDF, mids)
    sol = (A.transpose() * A).solve_right(A.transpose() * y)
    S, I, O = sol
    dev = max(max(abs(hi - (S * j + I * b + O)), abs(lo - (S * j + I * b + O))) for (b, j), (lo, hi, n) in cells.items())
    # with j-only slope
    A1 = matrix(RDF, [(j, 1) for (b, j) in cells]); s1 = (A1.transpose() * A1).solve_right(A1.transpose() * y)
    dev1 = max(max(abs(hi - (s1[0] * j + s1[1])), abs(lo - (s1[0] * j + s1[1]))) for (b, j), (lo, hi, n) in cells.items())
    nterms = sum(n for (_, _, n) in cells.values())
    # classical limit
    cl = sum(QQ(Rq(cq)(1)) * M ** (2 * j) * L ** b for b, Pb in enumerate(R3(T).list()) for j, cq in enumerate(R2(Pb).list()))
    fac = factor(cl)
    print("%s: order %d, Mdeg %d, cells %d, q-terms %d" % (knot, order, mdeg, len(cells), nterms))
    print("   band fit e = %.3f j + %.3f b + %.2f, max dev %.1f ;  j-only: e = %.3f j + %.2f, max dev %.1f" % (S, I, O, dev, s1[0], s1[1], dev1))
    print("   j-range per b:", [(b, min(j for (bb, j) in cells if bb == b), max(j for (bb, j) in cells if bb == b)) for b in range(order + 1)])
    print("   classical limit factors:", ' * '.join('(%s)^%d' % (str(f)[:60] + ('...' if len(str(f)) > 60 else ''), m) for f, m in fac))
