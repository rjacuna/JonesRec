"""For each stored operator and each L-power b: the j-range, the q-exponents at the two ends, the chord slope,
and the parabolic half-width coefficient kappa fitted from the middle of the row:  half-width(j) ~ kappa (j-jmin)(jmax-j).
Compare with the degree quadratics alpha_-, alpha_+ of J(N)/[N] (min/max degree ~ alpha N^2)."""
import sys, sqlite3, re
from sage.all import LaurentPolynomialRing, PolynomialRing, QQ, sage_eval, matrix, vector, RDF
con = sqlite3.connect('/Users/drakezhard/Projects/apoly/Jones Recurrence/jones_cache.db')
Rq = LaurentPolynomialRing(QQ, 'q'); q = Rq.gen(); R2 = PolynomialRing(Rq, 'qN'); qN = R2.gen(); R3 = PolynomialRing(R2, 'QqN'); QqN = R3.gen()
for knot in (sys.argv[1:] or ['4_1', '5_2', '6_1', '6_2', '6_3', '7_2', '8_1']):
    T = sage_eval(con.execute("select operator from knot_recurrences where knot=? and kind='A'", (knot,)).fetchone()[0].replace('^', '**'), locals={'q': q, 'qN': qN, 'QqN': QqN})
    cells = {}
    for b, Pb in enumerate(R3(T).list()):
        for j, cq in enumerate(R2(Pb).list()):
            es = [e for e, c in Rq(cq).dict().items() if c]
            if es: cells[(b, j)] = (min(es), max(es))
    order = max(b for b, j in cells)
    rows = con.execute("select n, value from jones where knot=? order by n", (knot,)).fetchall()
    deg = {}
    for n, v in rows:
        es = [int(x) for x in re.findall(r'q\^\(?(-?\d+)\)?', v)]
        if re.search(r'(^|[+-] )\d+( |$)', v.replace('*', ' ')): es.append(0)
        if es: deg[n] = (min(es), max(es))
    Ns = sorted(deg)[-6:]
    al = []
    for idx in (0, 1):
        A = matrix(QQ, [(N * N, N, 1) for N in Ns]); y = vector(QQ, [deg[N][idx] for N in Ns])
        al.append((A.transpose() * A).solve_right(A.transpose() * y))
    print("%s: order %d, alpha- = %s N^2 + %s N, alpha+ = %s N^2 + %s N" % (knot, order, al[0][0], al[0][1], al[1][0], al[1][1]))
    for b in range(order + 1):
        row = sorted((j, lo, hi) for (bb, j), (lo, hi) in cells.items() if bb == b)
        j0, j1 = row[0][0], row[-1][0]
        if j1 - j0 < 4: print("   b=%d: j %d..%d e %d..%d (short)" % (b, j0, j1, row[0][1], row[-1][2])); continue
        e0 = (row[0][1] + row[0][2]) / 2.0; e1 = (row[-1][1] + row[-1][2]) / 2.0
        S = (e1 - e0) / (j1 - j0)
        # kappa from the half-widths: hw(j) = (hi-lo)/2, chord dev: (lo,hi) around chord c(j) = e0 + S (j-j0)
        ks = []; devs = []
        for j, lo, hi in row[1:-1]:
            wgt = (j - j0) * (j1 - j); c = e0 + S * (j - j0)
            ks.append(((hi - lo) / 2.0) / wgt); devs.append(max(abs(hi - c), abs(lo - c)) / wgt)
        kmax = max(ks); kdev = max(devs)
        print("   b=%2d: j %2d..%2d  e %3d..%3d  chord slope %.2f  kappa(halfwidth) max %.3f  kappa(chord dev) max %.3f  1/(2k)=%.1f" % (b, j0, j1, row[0][1], row[-1][2], S, kmax, kdev, 1 / (2 * kmax)))
