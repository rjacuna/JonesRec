"""Factor SkeinA's and Culler's A_{8_5}; Newton polygons of (L-1)*A in (b, j=M^2-degree); cell counts.
Also: fit min/max q-degree of J_{8_5}(N)/[N] to quadratics."""
import json, re
from sage.all import PolynomialRing, QQ, ZZ, factor, Polyhedron, matrix, vector, RDF
R = PolynomialRing(QQ, 'M,L'); M, L = R.gens()
sk = open("out/8_5_A_skeina.txt").read().split("\n")[0].split("=", 1)[1].strip()
A_sk = R(sk.replace('^', '**'))
cul = open('/Users/drakezhard/Projects/A-polynomials/apolys_crossing_Culler/L108005.apoly').read().split(':=', 1)[1]
cul = cul.replace(';', '').replace('^', '**').replace('\n', ' ').replace(chr(10), ' ')
A_cu = R(eval(cul, {'M': M, 'L': L}))
for name, A in [('SkeinA', A_sk), ('Culler', A_cu)]:
    print(name, 'deg_L', A.degree(L), 'deg_M', A.degree(M), 'terms', len(A.dict()))
    print('  factors:', [(str(f)[:70], m) for f, m in factor(A)])
print('Culler divides SkeinA:', A_sk % A_cu == 0)
def polygon(P):
    pts = [(b, j) for (mdeg, b), c in {(e[0], e[1]): c for e, c in P.dict().items()}.items() for j in [mdeg // 2]] if False else None
    exps = [(e[1], e[0] // 2) for e in P.dict()]   # (b, j)
    assert all(e[0] % 2 == 0 for e in P.dict()), "odd M-degree"
    return Polyhedron(vertices=exps)
def cells_in(poly, jmargin=0):
    pts = []
    (bmin, jmin), (bmax, jmax) = [tuple(map(int, v)) for v in (poly.bounding_box())]
    for b in range(bmin, bmax + 1):
        js = [j for j in range(jmin, jmax + 1) if poly.contains((b, j))]
        if js: pts.append((b, min(js), max(js) + jmargin))
    return pts
for name, A in [('SkeinA', A_sk), ('Culler', A_cu)]:
    P = (L - 1) * A
    poly = polygon(P)
    rows = cells_in(poly)
    n0 = sum(hi - lo + 1 for b, lo, hi in rows)
    print(name, '(L-1)A polygon: order', P.degree(L), 'deg_{M^2}', P.degree(M) // 2, 'cells in polygon', n0,
          'rectangle', (P.degree(L) + 1) * (P.degree(M) // 2 + 1))
    print('   j-range per b:', rows)
    for cm in (20, 30, 40):
        print('   with content margin %d in j: cells %d' % (cm, sum(hi - lo + 1 + cm for b, lo, hi in rows)))
# degrees of J_{8_5}(N)/[N]
d = json.load(open('out/8_5_cjones.json'))['values']
lo, hi = {}, {}
for k, v in d.items():
    es = [int(m) if m else 0 for m in re.findall(r'q\^(-?\d+)', v['J_normalised_q'])]
    if 'q^' not in v['J_normalised_q'].split(' + ')[0]: es.append(0)
    lo[int(k)] = min(es); hi[int(k)] = max(es)
Ns = sorted(lo)
print('N, mindeg, maxdeg:', [(N, lo[N], hi[N]) for N in Ns[-6:]])
for nm, dd in (('min', lo), ('max', hi)):
    # fit a N^2 + b N + c on the last 8
    Nf = Ns[-8:]; Am = matrix(QQ, [(N * N, N, 1) for N in Nf]); y = vector(QQ, [dd[N] for N in Nf])
    sol = (Am.transpose() * Am).solve_right(Am.transpose() * y)
    res = max(abs(dd[N] - (sol[0] * N * N + sol[1] * N + sol[2])) for N in Nf)
    print('  %sdeg ~ %s N^2 + %s N + %s  (max residual %s)' % (nm, sol[0], sol[1], sol[2], res))
    # second differences
    print('   second differences:', [dd[N + 2] - 2 * dd[N + 1] + dd[N] for N in Ns[-10:-2]])
