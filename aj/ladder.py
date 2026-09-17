"""Ladder of knots between 6_2 and 8_5: for each, J values (two-bridge plat route), the reduced A-polynomial from SkeinA,
the cells of the (L-1)A Newton polygon with a content margin equal to deg_{M^2} A, then one-prime PM-Basis fit, recording
time and peak memory (macOS /usr/bin/time -l) in out/ladder.tsv.  Runs sequentially; a killed run is recorded as OOM.
    sage -python aj/ladder.py [--dry-run] [--knots 6_2,6_3,...] [--nmax 60] [--mem 8e7]"""
import sys, os, json, subprocess, re, time
KNOTS = ['6_2', '6_3', '7_1', '7_2', '7_3', '7_4', '7_5', '7_6', '7_7', '8_1', '8_2', '8_3', '8_4']
args = sys.argv[1:]
def opt(name, default, typ=str): return typ(args[args.index(name) + 1]) if name in args else default
DRY = '--dry-run' in args; knots = opt('--knots', ','.join(KNOTS)).split(','); NMAX = opt('--nmax', 60, int); MEM = opt('--mem', '8e7')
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
def cells_for(Ared, margin):
    P = (L - 1) * Ared
    poly = Polyhedron(vertices=[(e[1], e[0] // 2) for e in P.dict()])
    (bmin, jmin), (bmax, jmax) = [tuple(map(int, v)) for v in poly.bounding_box()]
    cells = []
    for b in range(bmin, bmax + 1):
        js = [j for j in range(jmin, jmax + 1) if poly.contains((b, j))]
        # the solver's shift index runs opposite to the L-exponent of A(M, L): cell b <-> L-exponent deg_L P - b
        if js: cells += [(bmax - b, j) for j in range(min(js), max(js) + margin + 1)]
    return sorted(cells), P.degree(L), P.degree(M) // 2
os.makedirs('out/ladder', exist_ok=True)
tsv = 'out/ladder.tsv'
if not os.path.exists(tsv): open(tsv, 'w').write("knot\torder\tdegM2\tmargin\tcells\tNJ\twindows\tseconds\tmaxrss_GB\tresult\n")
for knot in knots:
    Ared = apoly(knot); order = Ared.degree(L) + 1; dM2 = Ared.degree(M) // 2
    cells, ord2, dP = cells_for(Ared, dM2)
    cfile = 'out/ladder/%s_cells.json' % knot; json.dump(cells, open(cfile, 'w'))
    jfile = 'out/ladder/%s_cjones.json' % knot
    NJ = max(int(k) for k in json.load(open(jfile))['values']) if os.path.exists(jfile) else 0
    W = max(4, NMAX - order - 6)
    print("%s: order %d (deg_L A = %d), deg_{M^2} A = %d, margin %d -> %d cells, dmax %d; J up to %d, fit windows %d" % (
        knot, order, order - 1, dM2, dM2, len(cells), dP + dM2, NJ, W), flush=True)
    if DRY: continue
    if NJ < NMAX:
        subprocess.run(['sage', '-python', 'skein/modjones.py', '--bridge', knot, '--crossings', knot.split('_')[0], '--nmax', str(NMAX), '--jobs', '2', '--out', jfile], check=True)
        NJ = NMAX
    W = NJ - order - 6
    cmd = ['/usr/bin/time', '-l', 'sage', '-python', 'aj/pmbasis.py', jfile, str(order), '--dmax=%d' % (dP + dM2), '--cells=%s' % cfile, '--windows=%d' % W, '--ckpt=out/ladder/ck_%s' % knot, '--out=out/ladder/%s_pm.json' % knot]
    t0 = time.time()
    r = subprocess.run(cmd, capture_output=True, text=True, env=dict(os.environ, PM_MEM=MEM, PYTHONUNBUFFERED='1'))
    dt = time.time() - t0
    log = r.stdout + r.stderr; open('out/ladder/%s_pm.log' % knot, 'w').write(log)
    rss = re.search(r'(\d+)\s+maximum resident set size', log); rss = int(rss.group(1)) / 1e9 if rss else float('nan')
    res = re.search(r'operator mod p: (.*)', log); res = res.group(1) if res else ('OOM/killed' if r.returncode < 0 or 'Killed' in log else 'no result (rc %d)' % r.returncode)
    open(tsv, 'a').write("%s\t%d\t%d\t%d\t%d\t%d\t%d\t%.0f\t%.2f\t%s\n" % (knot, order, dM2, dM2, len(cells), NJ, W, dt, rss, res))
    print("   -> %.0f s, peak %.2f GB: %s" % (dt, rss, res), flush=True)
