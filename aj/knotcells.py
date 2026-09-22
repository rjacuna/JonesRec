"""Knot data shared by the solvers: SkeinA's reduced A-polynomial, the cells of the (L-1)A Newton polygon with a content
margin, and the orientation of the J data relative to SkeinA's diagram (Jones-polynomial test)."""
import sys, os, json, subprocess, re
SKEINA = os.path.expanduser('~/Projects/SkeinA')
def _skeina_binary():
    """The newest built SkeinA (its version is in the build path, so a bump must not break this side)."""
    import glob
    cands = glob.glob(SKEINA + '/dist-newstyle/build/*/ghc-*/skeina-*/x/skeina/build/skeina/skeina')
    key = lambda f: tuple(int(x) for x in f.split('/skeina-')[1].split('/')[0].split('.'))
    return max(cands, key=key) if cands else SKEINA + '/dist-newstyle/build/aarch64-osx/ghc-9.10.3/skeina-0.2.1.0/x/skeina/build/skeina/skeina'
BIN = _skeina_binary()
from sage.all import PolynomialRing, QQ, factor, Polyhedron
R = PolynomialRing(QQ, 'M,L'); M, L = R.gens()
def knot_pd(knot):
    """The 0-based PD code recorded with the knot's honest values in the store (knots the pipeline brought in), else
    None: those knots are then looked up in SkeinA's own tables by name."""
    from jdb import JDB
    m = JDB().knot_meta(knot) or {}
    pd = m.get('pd')
    return [pd[i:i + 4] for i in range(0, len(pd), 4)] if pd else None

def apoly(knot, pd=None):
    """SkeinA's reduced A-polynomial.  With `pd` (a 0-based PD code; by default the one the store records for the
    knot, if any) SkeinA runs on THAT diagram -- its `group` command reads data/pd.txt from the working directory, so
    a scratch directory holding one line does it -- which is what makes a knot outside its tables, or a specific
    diagram of one inside them, work: the Jones-orientation test then compares J against the same diagram."""
    if pd is None: pd = knot_pd(knot)
    cwd = SKEINA
    if pd is not None:
        import tempfile
        cwd = tempfile.mkdtemp(prefix='skeina_' + knot + '_'); os.makedirs(os.path.join(cwd, 'data'))
        open(os.path.join(cwd, 'data', 'pd.txt'), 'w').write("%s 1 %s\n" % (knot, ' '.join(','.join(str(x) for x in c) for c in pd)))
        open(os.path.join(cwd, 'data', 'groups.txt'), 'w').write("# no SnapPy presentations here: the diagram above is the input\n")
    # SkeinA keeps every evaluation point, prime and result in its store (v0.2.0); pointing the scratch
    # directory's run at the real store makes a repeated knot instant and a killed run resumable
    env = dict(os.environ, PATH=os.path.expanduser('~/.ghcup/bin') + ':' + os.environ['PATH'], SKEINA_STORE=os.path.join(SKEINA, 'store'))
    out = subprocess.run([BIN, 'group', knot], capture_output=True, text=True, cwd=cwd, env=env).stdout
    lines = [l for l in out.splitlines() if 'A(M,L)' in l]
    if not lines: raise RuntimeError("SkeinA gave no A-polynomial for %s%s: %s" % (knot, ' (own diagram)' if pd is not None else '', out.strip().splitlines()[-1:] or out))
    line = lines[0].split('=', 1)[1]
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
def jones_orientation(knot, jfile, pd=None):
    """Chirality of the J data relative to SkeinA's diagram (the store's recorded PD for the knot, else SkeinA's
    data/pd.txt, the crossing cospan behind `skeina group`): the N = 2 value is the Jones polynomial; equal to
    V(t = q) of that diagram -> 'plain', to V(t = 1/q) -> 'mirror'.  The N = 2 value comes from `jfile` when it exists,
    else from the store."""
    from sage.all import Link, LaurentPolynomialRing, ZZ, var
    sys.path.insert(0, 'skein'); from import_cache import parse
    if pd is None: pd = knot_pd(knot)
    if pd is not None: pd = [[x + 1 for x in c] for c in pd]
    else:
        for line in open(SKEINA + '/data/pd.txt'):
            ws = line.split()
            if len(ws) >= 3 and ws[0] == knot and ws[1] == '1': pd = [[int(x) + 1 for x in c.split(',')] for c in ws[2:]]
    if pd is None: return None
    R = LaurentPolynomialRing(ZZ, 't'); V = R(Link(pd).jones_polynomial(variab='t').substitute(t=var('t')))
    Vq = {int(e): int(c) for e, c in V.dict().items()}
    if os.path.exists(jfile): J2 = parse(json.load(open(jfile))['values']['2']['J_normalised_q'])
    else:
        from jdb import JDB
        J = JDB().honest(knot)
        if len(J) < 2: return None
        J2 = J[1]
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
