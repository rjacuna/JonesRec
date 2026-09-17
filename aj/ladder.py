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
DRY = '--dry-run' in args; knots = opt('--knots', ','.join(KNOTS)).split(','); NMAX = opt('--nmax', 0, int); MEM = opt('--mem', '8e7'); ORIENT = opt('--orient', 'auto'); SIGX = opt('--sigma-extra', 800, int); MARGX = opt('--margin-extra', 0, int); SOLVER = opt('--solver', 'pmbasis'); HONEST = opt('--honest', 30, int)
sys.path.insert(0, 'aj'); from knotcells import apoly, cells_for, jones_orientation, stored_orientation, SKEINA, BIN, R, M, L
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
    if SOLVER != 'qholo' and NJ < (NMAX or (60 if NJ == 0 else 0)):
        jfile = 'out/ladder/%s_cjones.json' % knot
        subprocess.run(['sage', '-python', 'skein/modjones.py', '--bridge', knot, '--crossings', knot.split('_')[0], '--nmax', str(NMAX or 60), '--jobs', '2', '--out', jfile], check=True)
        NJ = NMAX or 60
    W = NJ - order - 6
    orient, orients = decide()
    if SOLVER == 'qholo':
        # honest polynomial values (for the exact certificates) only to --honest (default 30); the engine supplies the
        # rest pointwise
        if NJ < HONEST:
            jfile = 'out/ladder/%s_cjones.json' % knot
            subprocess.run(['sage', '-python', 'skein/modjones.py', '--bridge', knot, '--crossings', knot.split('_')[0], '--nmax', str(HONEST), '--jobs', '2', '--out', jfile], check=True); NJ = HONEST
        t0 = time.time(); logf = 'out/ladder/%s_qholo.log' % knot
        with open(logf, 'w') as f:   # streamed live, so progress is visible while the solver runs
            for cmd in (['recC', knot, '--nmax', str(NMAX or NJ), '--procs', '8'], ['ahat', knot, '--orient', orient, '--margin-extra', str(MARGX), '--margin-auto', '--procs', '8']):
                subprocess.run(['sage', '-python', 'aj/qholo.py'] + cmd, stdout=f, stderr=subprocess.STDOUT, text=True, env=dict(os.environ, PYTHONUNBUFFERED='1'))
        logs = open(logf).read(); dt = time.time() - t0
        res = re.search(r'Ahat\(%s\): (order .*)' % knot, logs); res = res.group(1) if res else 'no result'
        open(tsv, 'a').write("%s\t%d\t%d\t%d\t%d\t%d\t%d\t%.0f\t%.2f\t%s\t%s\n" % (knot, order, dM2 - MARGX, dM2, len(cells), NJ, W, dt, float('nan'), orient, 'qholo: ' + res))
        print("   -> qholo: %.0f s: %s" % (dt, res), flush=True); continue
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
