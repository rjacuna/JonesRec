"""Ladder of knots between 6_2 and 8_5: for each, J values (two-bridge plat route), the reduced A-polynomial from SkeinA,
the cells of the (L-1)A Newton polygon with a content margin equal to deg_{M^2} A, then one-prime PM-Basis fit, recording
time and peak memory (macOS /usr/bin/time -l) in out/ladder.tsv.  Runs sequentially; a killed run is recorded as OOM.
    sage -python aj/ladder.py [--dry-run] [--knots 6_2,6_3,...] [--nmax 60] [--mem 8e7]
J values: out/ladder/<knot>_cjones.json, else out/<knot>_cjones.json (e.g. imported by skein/import_cache.py); computed with
the skein engine only when there is no file (to --nmax, default 60) or when --nmax is given explicitly and exceeds the file."""
import sys, os, json, subprocess, re, time
KNOTS = ['6_2', '6_3', '7_1', '7_2', '7_3', '7_4', '7_5', '7_6', '7_7', '8_1', '8_2', '8_3', '8_4']
args = sys.argv[1:]
def opt(name, default, typ=str): return typ(args[args.index(name) + 1]) if name in args else default
DRY = '--dry-run' in args; knots = opt('--knots', ','.join(KNOTS)).split(','); NMAX = opt('--nmax', 0, int); MEM = opt('--mem', '8e7'); ORIENT = opt('--orient', 'auto'); SIGX = opt('--sigma-extra', 800, int); MARGX = opt('--margin-extra', 0, int)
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
os.makedirs('out/ladder', exist_ok=True)
tsv = 'out/ladder.tsv'
if not os.path.exists(tsv): open(tsv, 'w').write("knot\torder\tdegM2\tmargin\tcells\tNJ\twindows\tseconds\tmaxrss_GB\torientation\tresult\n")
for knot in knots:
    Ared = apoly(knot); order = Ared.degree(L) + 1; dM2 = Ared.degree(M) // 2 + MARGX   # content margin: deg_{M^2} A (+ extra)
    cells_plain, ord2, dP = cells_for(Ared, dM2, False)
    cfile = 'out/ladder/%s_cells.json' % knot
    jfile = 'out/ladder/%s_cjones.json' % knot
    if not os.path.exists(jfile) and os.path.exists('out/%s_cjones.json' % knot): jfile = 'out/%s_cjones.json' % knot
    NJ = max(int(k) for k in json.load(open(jfile))['values']) if os.path.exists(jfile) else 0
    W = max(4, max(NJ, NMAX or 60) - order - 6)
    def decide():
        if ORIENT != 'auto': return ORIENT, [ORIENT]
        o = (jones_orientation(knot, jfile) if os.path.exists(jfile) else None) or stored_orientation(knot, cells_plain, order)
        return (o, [o]) if o else ('plain', ['plain', 'mirror'])
    orient, orients = decide(); cells, _, _ = cells_for(Ared, dM2, orient == 'mirror'); json.dump(cells, open(cfile, 'w'))
    print("%s: order %d (deg_L A = %d), deg_{M^2} A = %d, margin %d -> %d cells, dmax %d; J up to %d, fit windows %d; orientation %s%s" % (
        knot, order, order - 1, dM2 - MARGX, dM2, len(cells), dP + dM2, NJ, W, orient, '' if len(orients) == 1 else ' (decided once J values exist, else both)'), flush=True)
    if DRY: continue
    if NJ < (NMAX or (60 if NJ == 0 else 0)):
        jfile = 'out/ladder/%s_cjones.json' % knot
        subprocess.run(['sage', '-python', 'skein/modjones.py', '--bridge', knot, '--crossings', knot.split('_')[0], '--nmax', str(NMAX or 60), '--jobs', '2', '--out', jfile], check=True)
        NJ = NMAX or 60
    W = NJ - order - 6
    orient, orients = decide()
    for orient in orients:
        cells, _, _ = cells_for(Ared, dM2, orient == 'mirror'); json.dump(cells, open(cfile, 'w'))
        cmd = ['/usr/bin/time', '-l', 'sage', '-python', 'aj/pmbasis.py', jfile, str(order), '--dmax=%d' % (dP + dM2), '--cells=%s' % cfile, '--windows=%d' % W,
               '--sigma-extra=%d' % SIGX, '--ckpt=out/ladder/ck_%s' % knot, '--out=out/ladder/%s_pm.json' % knot]
        t0 = time.time()
        r = subprocess.run(cmd, capture_output=True, text=True, env=dict(os.environ, PM_MEM=MEM, PYTHONUNBUFFERED='1'))
        dt = time.time() - t0
        log = r.stdout + r.stderr; open('out/ladder/%s_pm_%s.log' % (knot, orient), 'w').write(log)
        rss = re.search(r'(\d+)\s+maximum resident set size', log); rss = int(rss.group(1)) / 1e9 if rss else float('nan')
        res = re.search(r'operator mod p: (.*)', log); res = res.group(1) if res else ('OOM/killed' if r.returncode < 0 or 'Killed' in log else 'no result (rc %d)' % r.returncode)
        rd = re.search(r'depth 0 order \d+ done: rdeg min/max (\d+)', log)
        open(tsv, 'a').write("%s\t%d\t%d\t%d\t%d\t%d\t%d\t%.0f\t%.2f\t%s\t%s\n" % (knot, order, dM2 - MARGX, dM2, len(cells), NJ, W, dt, rss, orient, res + ('' if 'operator' in res or not rd else '; min row degree %s' % rd.group(1))))
        print("   -> %s orientation: %.0f s, peak %.2f GB: %s" % (orient, dt, rss, res), flush=True)
        if 'operator' in res or 'OOM' in res: break
