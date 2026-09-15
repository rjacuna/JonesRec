"""Does a q-Pochhammer basis in x = q^N collapse the q-support of the stored operators' coefficient rows?
For row b of a stored operator, u_b(q, x) = sum_j u_{bj}(q) x^j; expand in the Newton basis with nodes x_i (i=0,1,...):
u_b = sum_k v_k(q) prod_{i<k} (x - x_i); nodes q^{-i} give (x;q)_k up to scalars, nodes q^{i} give (x;q^{-1})_k.
Report the q-spread (max-min exponent over the row) and per-cell spreads in each basis."""
import sys, sqlite3
from sage.all import LaurentPolynomialRing, PolynomialRing, QQ, sage_eval, FractionField
con = sqlite3.connect('/Users/drakezhard/Projects/apoly/Jones Recurrence/jones_cache.db')
Rq = LaurentPolynomialRing(QQ, 'q'); q = Rq.gen(); R2 = PolynomialRing(Rq, 'qN'); qN = R2.gen(); R3 = PolynomialRing(R2, 'QqN'); QqN = R3.gen()
Fq = FractionField(PolynomialRing(QQ, 'q')); qq = Fq.gen()
knot = sys.argv[1]; brow = int(sys.argv[2]) if len(sys.argv) > 2 else None
T = sage_eval(con.execute("select operator from knot_recurrences where knot=? and kind='A'", (knot,)).fetchone()[0].replace('^', '**'), locals={'q': q, 'qN': qN, 'QqN': QqN})
rows = R3(T).list()
def spread_poly(f):
    """f in Fq: (numerator degree span, denominator degree) -> report num span if den is a monomial-ish"""
    num = f.numerator(); den = f.denominator()
    nz = [e for e, c in enumerate(num.list()) if c]
    return (max(nz) - min(nz) if nz else -1, den.degree(), len(nz))
def newton_coeffs(coeffs, nodes):
    """coeffs: list of u_j in Fq (polynomial sum u_j x^j); return Newton coefficients v_k for nodes[0..deg]."""
    # evaluate the polynomial at the nodes, then divided differences
    deg = len(coeffs) - 1
    vals = []
    for x in nodes[:deg + 1]:
        acc = Fq(0)
        for c in reversed(coeffs): acc = acc * x + c
        vals.append(acc)
    dd = list(vals)
    out = [dd[0]]
    for k in range(1, deg + 1):
        dd = [(dd[i + 1] - dd[i]) / (nodes[i + k] - nodes[i]) for i in range(len(dd) - 1)]
        out.append(dd[0])
    return out
for b, Pb in enumerate(rows):
    if brow is not None and b != brow: continue
    cl = R2(Pb).list()
    coeffs = [Fq(sum(QQ(c) * qq ** e for e, c in Rq(cq).dict().items())) for cq in cl]
    mono = [spread_poly(c) for c in coeffs if c != 0]
    print("%s b=%d: monomial basis: cells %d, total q-span %d, max cell span %d, total terms %d" % (
        knot, b, len(mono), max(e for c in coeffs if c != 0 for e, cc in enumerate(c.numerator().list()) if cc) - min(e for c in coeffs if c != 0 for e, cc in enumerate(c.numerator().list()) if cc), max(m[0] for m in mono), sum(m[2] for m in mono)))
    for name, nodes in (('(x;q)_k  nodes q^-i', [qq ** (-i) for i in range(len(coeffs))]),
                        ('(x;1/q)_k nodes q^i', [qq ** i for i in range(len(coeffs))]),
                        ('nodes q^(i+1)', [qq ** (i + 1) for i in range(len(coeffs))]),
                        ('nodes alternating q^i,q^-i', [qq ** ((-1) ** i * ((i + 1) // 2)) for i in range(len(coeffs))])):
        v = newton_coeffs(coeffs, nodes)
        sp = [spread_poly(c) for c in v if c != 0]
        dens = max(m[1] for m in sp)
        print("   %-28s cells %d, max cell num-span %d, sum num-spans %d, max den degree %d, total terms %d" % (name, len(sp), max(m[0] for m in sp), sum(m[0] + 1 for m in sp), dens, sum(m[2] for m in sp)))
