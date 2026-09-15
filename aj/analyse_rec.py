"""Analyse a recovered operator (rec_a.py --out JSON): support per row, lens parameters, classical-limit factorisation,
and (optionally) whether the stored Jones-Recurrence operator is a left multiple c(q,M) * ours."""
import sys, json, sqlite3
from sage.all import LaurentPolynomialRing, PolynomialRing, QQ, ZZ, sage_eval, factor, FractionField
path = sys.argv[1]; knot = sys.argv[2] if len(sys.argv) > 2 else None
d = json.load(open(path))
coef = {(b, j, e): ZZ(c) for b, j, e, c in d['coefficients']}
order = max(b for b, j, e in coef); Mdeg = max(j for b, j, e in coef)
print("order %d, Mdeg %d, %d q-terms, %d cells" % (order, Mdeg, len(coef), len({(b, j) for b, j, e in coef})))
for b in range(order + 1):
    cells = {}
    for (bb, j, e) in coef:
        if bb == b: cells.setdefault(j, []).append(e)
    if not cells: print("  b=%d: empty" % b); continue
    js = sorted(cells); j0, j1 = js[0], js[-1]
    lo = {j: min(cells[j]) for j in js}; hi = {j: max(cells[j]) for j in js}
    e0 = (lo[j0] + hi[j0]) / 2.0; e1 = (lo[j1] + hi[j1]) / 2.0
    S = (e1 - e0) / (j1 - j0) if j1 > j0 else 0
    kap = max((((hi[j] - lo[j]) / 2.0) / ((j - j0) * (j1 - j))) for j in js if j0 < j < j1) if j1 - j0 > 1 else 0
    print("  b=%2d: j %2d..%2d  e %4d..%4d  chord slope %.2f  kappa %.3f  max cell span %d  terms %d" % (
        b, j0, j1, lo[j0], hi[j1], S, kap, max(hi[j] - lo[j] for j in js), sum(len(v) for v in cells.values())))
    print("        " + " ".join("j%d:[%d,%d]" % (j, lo[j], hi[j]) for j in js))
RML = PolynomialRing(QQ, 'M,L'); M, L = RML.gens()
cl = sum(c * M ** (2 * j) * L ** b for (b, j, e), c in coef.items())
print("classical limit factors:", [(str(f)[:80], m) for f, m in factor(cl)])
if knot:
    con = sqlite3.connect('/Users/drakezhard/Projects/apoly/Jones Recurrence/jones_cache.db')
    Rq = LaurentPolynomialRing(QQ, 'q'); q = Rq.gen(); R2 = PolynomialRing(Rq, 'qN'); qN = R2.gen(); R3 = PolynomialRing(R2, 'QqN'); QqN = R3.gen()
    T = sage_eval(con.execute("select operator from knot_recurrences where knot=? and kind='A'", (knot,)).fetchone()[0].replace('^', '**'), locals={'q': q, 'qN': qN, 'QqN': QqN})
    F = FractionField(PolynomialRing(QQ, 'q,x')); qq, x = F.gens()
    ours = {}
    for (b, j, e), c in coef.items(): ours[b] = ours.get(b, 0) + c * qq ** e * x ** j
    stored = {}
    for b, Pb in enumerate(R3(T).list()):
        for j, cq in enumerate(R2(Pb).list()):
            for e, c in Rq(cq).dict().items(): stored[b] = stored.get(b, 0) + QQ(c) * qq ** e * x ** j
    ratios = {b: stored[b] / ours[b] for b in ours if b in stored}
    same = len(set(ratios.values())) == 1
    r = list(ratios.values())[0]
    print("stored operator = c(q,M) * ours with the same c for every L-power:", same)
    if same:
        num, den = r.numerator(), r.denominator()
        print("   c = (%s...) / (%s)" % (str(factor(num))[:200], str(factor(den))[:100]))
