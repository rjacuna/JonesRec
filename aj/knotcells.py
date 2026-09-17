"""Knot data shared by the solvers: SkeinA's reduced A-polynomial, the cells of the (L-1)A Newton polygon with a content
margin, and the orientation of the J data relative to SkeinA's diagram (Jones-polynomial test)."""
import sys, os, json, subprocess, re
SKEINA = os.path.expanduser('~/Projects/SkeinA'); BIN = SKEINA + '/dist-newstyle/build/aarch64-osx/ghc-9.10.3/skeina-0.1.0.0/x/skeina/build/skeina/skeina'
from sage.all import PolynomialRing, QQ, factor, Polyhedron
R = PolynomialRing(QQ, 'M,L'); M, L = R.gens()
def apoly(knot):
    out = subprocess.run([BIN, 'group', knot], capture_output=True, text=True, cwd=SKEINA, env=dict(os.environ, PATH=os.path.expanduser('~/.ghcup/bin') + ':' + os.environ['PATH'])).stdout
    line = [l for l in out.splitlines() if 'A(M,L)' in l][0].split('=', 1)[1]
    A = R(re.sub(r'\s*\[deg.*', '', line).strip().replace('^', '**'))
    Ared = R(1)
    for f, m in factor(A): Ared *= f
    return Ared
def cells_for(Ared, margin, mirror):
    """Cells (b, j) of the (L-1)A Newton polygon with a content margin in j. `mirror` reflects b -> deg_L - b: SkeinA's
    diagram of a chiral knot may be the mirror image of the one behind the J values (5_1 and 6_1 are, 6_2/7_2/8_1 are not),
    and mirroring the knot sends L -> 1/L, i.e. reverses the shift index."""
    P = (L - 1) * Ared
    poly = Polyhedron(vertices=[(e[1], e[0] // 2) for e in P.dict()])
    (bmin, jmin), (bmax, jmax) = [tuple(map(int, v)) for v in poly.bounding_box()]
    cells = []
    for b in range(bmin, bmax + 1):
        js = [j for j in range(jmin, jmax + 1) if poly.contains((b, j))]
        if js: cells += [((bmax - b) if mirror else b, j) for j in range(min(js), max(js) + margin + 1)]
    return sorted(cells), P.degree(L), P.degree(M) // 2
def jones_orientation(knot, jfile):
    """Chirality of the J data relative to SkeinA's diagram (data/pd.txt, the crossing cospan behind `skeina group`): the
    N = 2 value is the Jones polynomial; equal to V(t = q) of SkeinA's diagram -> 'plain', to V(t = 1/q) -> 'mirror'."""
    from sage.all import Link, LaurentPolynomialRing, ZZ, var
    sys.path.insert(0, 'skein'); from import_cache import parse
    pd = None
    for line in open(SKEINA + '/data/pd.txt'):
        ws = line.split()
        if len(ws) >= 3 and ws[0] == knot and ws[1] == '1': pd = [[int(x) + 1 for x in c.split(',')] for c in ws[2:]]
    if pd is None: return None
    R = LaurentPolynomialRing(ZZ, 't'); V = R(Link(pd).jones_polynomial(variab='t').substitute(t=var('t')))
    Vq = {int(e): int(c) for e, c in V.dict().items()}
    J2 = parse(json.load(open(jfile))['values']['2']['J_normalised_q'])
    if J2 == Vq: return 'plain'
    if J2 == {-e: c for e, c in Vq.items()}: return 'mirror'
    return None
def stored_orientation(knot, cells_plain, order):
    """If the Jones Recurrence cache has an operator for the knot, decide the orientation from its support: the stored
    operator's (b, j) support must fit the cells' per-b ranges in one orientation (up to its extra width)."""
    path = 'out/%s_stored.json' % knot
    if not os.path.exists(path): return None
    supp = {(b, j) for b, j, e, v in json.load(open(path))['coefficients']}
    lo = lambda C: [min((j for bb, j in C if bb == b), default=None) for b in range(order + 1)]
    ls, lp = lo(supp), lo(cells_plain); lm = list(reversed(lp))
    # compare the shapes of the lower edges: the orientation whose lower edge is (weakly) below the stored one everywhere
    fits = lambda edge: all(e is not None and e <= s for e, s in zip(edge, ls))
    if fits(lp) and not fits(lm): return 'plain'
    if fits(lm) and not fits(lp): return 'mirror'
    return None
