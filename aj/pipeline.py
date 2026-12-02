"""Close a knot: from any notation SnapPy accepts to a certified rec_C and Ahat in the store, with the AJ check.

    sage -python aj/pipeline.py SPEC [SPEC ...] [--procs P] [--honest 30] [--points 180] [--colours 400]
                                [--max-colours 1200] [--max-order 20] [--max-points N] [--primes 3] [--stages honest,points,recC,ahat,aj]
                                [--name NAME] [--identify] [--dry-run] [--show] [--show-core 60]

SPEC, one knot in any of these notations:

    8_8   K8_8   11a_1   K11a_1     KnotInfo's names: Rolfsen's table through 10 crossings, KnotInfo's 11a_1 style above
    K8a4  K11a1  K13n1             Hoste-Thistlethwaite names, as spherogram and SnapPy spell them
    m004  s000  v0001  o9_37770     SnapPy census manifolds that are knot exteriors (Manifold.exterior_to_link)
    T(3,4)                          torus knots
    b(25,9)   25/9                  two-bridge knots by their Schubert fraction (numerator closure of the rational tangle)
    DT:hahCFHBGAED   DT:[6,12,16,4,14,2,10,8]          Dowker-Thistlethwaite codes, alphabetical or numerical
    PD:[[4,15,5,0],[0,5,1,6],...]   or the bare list   PD codes in spherogram's 0-based convention (1-based is accepted)
    braid:[-1,-1,-1,-2,1,3,-2,3,3]                      a braid word, closed

The diagram is identified against KnotInfo (prime knots through 13 crossings), which fixes the canonical name the store
files everything under -- '8_8', '11a_1' -- and reports whether the diagram is the mirror of KnotInfo's.  A knot KnotInfo
does not know keeps the name it came with (K14n1, o9_37770) or gets one from its DT code.  Everything is up to mirror
image: the engine computes J of the presentation it is given, and the mirror's coloured Jones is J(1/q).

The stages, each skipped when the store already holds its result:

    honest   J(N) for N <= --honest exactly, by the skein engine, on the presentation the resolver picks (the two-bridge
             4-plat, a 3-strand braid's Markov closure, else spherogram's bridge position); recorded as the knot's meta
    points   J at --points Kauffman points x --colours colours per prime, --primes primes (aj/qholo.py precompute)
    recC     the recurrence of the Habiro coefficients, growing colours to --max-colours (aj/qholo.py recC --grow)
    ahat     the non-commutative A-polynomial from rec_C, margin found by scan (aj/qholo.py ahat --margin-auto)
    aj       eps(Ahat) against SkeinA's A-polynomial (aj/check_aj.py); SkeinA is handed this knot's own diagram when it
             is not in its tables

--show prints the knot's certified rec_C and Ahat at the end in Garoufalidis' E, Q notation (aj/pretty.py: each
E-coefficient with its (1 - q^a Q^b) factors pulled out, cores longer than --show-core terms abbreviated), and with the
aj stage eps(Ahat) factored over Z[M, L] in the orientation where A_K divides it.

Each stage runs as its own process and logs to out/pipeline/<name>_<stage>.log; a failure stops the knot there.
Knots run one at a time, and every pool of workers -- the engine's colour batches and the solver's nullspaces -- is
sized to 30% of RAM (--mem-frac / JR_MEM_FRAC) so the machine stays usable while a knot runs.
"""
import sys, os, re, ast, json, time, hashlib, argparse, subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, '..'))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(ROOT, 'skein'))

STAGES = ('honest', 'points', 'recC', 'ahat', 'aj')


# ----------------------------------------------------------------------------------------------------------------------
# resolving a specification to a diagram and a name
# ----------------------------------------------------------------------------------------------------------------------
class Knot:
    """What the pipeline knows about one knot: `spec` as given, `name` (canonical), `link` (spherogram), `pd` (0-based),
    `crossings`, `knotinfo` (the KnotInfo entry or None), `mirror` (the diagram is the mirror of KnotInfo's; None when
    unidentified), `two_bridge` ((p, q) or None), `braid` (a 3-strand word or None), `source` (how it was read)."""
    def __init__(self, **kw): self.__dict__.update(kw)
    def __repr__(self):
        return "%s: %s, %d crossings%s%s%s" % (
            self.spec, self.name, self.crossings,
            '' if self.knotinfo is None else ' = KnotInfo %s%s' % (self.knotinfo.name, ' (mirror)' if self.mirror else ''),
            ' two-bridge b%s' % (self.two_bridge,) if self.two_bridge else '',
            ' 3-braid %s' % (self.braid,) if self.braid else '')

def _pd_list(v):
    """A PD code as a list of 4-lists of 0-based ints; 1-based input (KnotInfo, KnotAtlas) is shifted down."""
    pd = [[int(x) for x in c] for c in v]
    if any(len(c) != 4 for c in pd): raise ValueError("a PD code is a list of 4-tuples")
    labels = sorted({x for c in pd for x in c})
    if labels and labels[0] == 1 and labels[-1] == 2 * len(pd): pd = [[x - 1 for x in c] for c in pd]
    return pd

def parse_spec(spec):
    """(spherogram Link, hints) for one specification; hints may carry two_bridge, braid, htw, census, knotinfo."""
    import spherogram
    from spherogram import Link
    s = spec.strip(); hints = {}
    if s[:1] in '[(':
        v = ast.literal_eval(s)
        if v and all(isinstance(x, (list, tuple)) for x in v): return Link(_pd_list(v)), hints
        w = [int(x) for x in v]; hints['braid'] = w; return Link(braid_closure=w), hints
    m = re.match(r'^(pd|braid|dt)\s*:\s*(.+)$', s, re.I)
    if m:
        kind, rest = m.group(1).lower(), m.group(2).strip()
        if kind == 'pd': return Link(_pd_list(ast.literal_eval(rest))), hints
        if kind == 'braid':
            w = [int(x) for x in (ast.literal_eval(rest) if rest[:1] in '[(' else rest.replace(',', ' ').split())]
            hints['braid'] = w; return Link(braid_closure=w), hints
        return Link('DT:' + rest), hints
    m = re.match(r'^b\(\s*(\d+)\s*,\s*(\d+)\s*\)$', s) or re.match(r'^(\d+)/(\d+)$', s)
    if m:
        from math import gcd
        from spherogram import RationalTangle
        p, q = int(m.group(1)), int(m.group(2))
        if not (0 < q < p and p % 2 == 1 and gcd(p, q) == 1): raise ValueError("b(p, q) needs 0 < q < p, p odd, coprime: %s" % s)
        hints['two_bridge'] = (p, q); return RationalTangle(p, q).numerator_closure(), hints
    if re.match(r'^T\(\s*\d+\s*,\s*\d+\s*\)$', s): return Link(s.replace(' ', '')), hints
    m = re.match(r'^K?(\d+)([an])?_(\d+)$', s)                       # KnotInfo: 8_8, K8_8, 11a_1, K11a_1
    if m:
        cr, letter, idx = int(m.group(1)), m.group(2), int(m.group(3))
        if cr <= 10 and letter is None: hints['knotinfo'] = 'K%d_%d' % (cr, idx); return Link('%d_%d' % (cr, idx)), hints
        if letter is None: raise ValueError("%s: knots above 10 crossings are named 11a_1 / K11a1 style" % s)
        hints['knotinfo'] = 'K%d%s_%d' % (cr, letter, idx); return Link('K%d%s%d' % (cr, letter, idx)), hints
    if re.match(r'^K\d+[an]\d+$', s): hints['htw'] = s; return Link(s), hints
    if re.match(r'^L\d+[an]\d+', s): raise ValueError("%s is a link; the engine takes knots" % s)
    if re.match(r'^([msvt]\d{3,6}|o9_\d{5})$', s):
        import snappy
        M = snappy.Manifold(s)
        if M.num_cusps() != 1: raise ValueError("%s has %d cusps; a knot exterior has one" % (s, M.num_cusps()))
        hints['census'] = s
        try: return M.exterior_to_link(), hints
        except Exception as e: raise ValueError("%s: SnapPy cannot present it as a knot in S^3 (%s)" % (s, e))
    try: return Link(s), hints
    except Exception: pass
    raise ValueError("cannot read %r as a knot: see the notations in aj/pipeline.py" % spec)

def identify(pd):
    """(KnotInfo entry, mirror) of a prime knot diagram through 13 crossings, (None, None) beyond KnotInfo's tables."""
    import sage.all                                   # sage.knots imported on its own trips a circular import
    from sage.knots.link import Link as SLink
    try: r = SLink([[i + 1 for i in c] for c in pd]).get_knotinfo()
    except Exception: return None, None
    parts = r.to_knotinfo() if hasattr(r, 'to_knotinfo') else [r if isinstance(r, tuple) else (r, None)]
    if len(parts) != 1: raise ValueError("composite knot (%s); the pipeline takes prime knots" % ' # '.join(k.name for k, _ in parts))
    k, mut = parts[0]
    mirror = mut is not None and getattr(mut, 'name', str(mut)) in ('mirror_image', 'concordance_inverse')
    return k, bool(mirror)

def resolve(spec, name=None):
    """The Knot a specification describes: diagram, canonical name, KnotInfo identity, presentation hints."""
    link, hints = parse_spec(spec)
    if len(link.link_components) != 1: raise ValueError("%s is a link with %d components; the engine takes knots" % (spec, len(link.link_components)))
    pd = [list(map(int, c)) for c in link.PD_code()]
    k, mirror = identify(pd)
    two_bridge = hints.get('two_bridge'); braid = hints.get('braid') if hints.get('braid') and max(abs(x) for x in hints['braid']) <= 2 else None
    if k is not None:
        cname = k.name[1:]                                            # 'K8_8' -> '8_8', 'K11a_1' -> '11a_1'
        def col(f, default=None):
            try: return f()                                           # KnotInfo's 13-crossing rows lack some columns
            except Exception: return default
        crossings = int(col(k.crossing_number, len(pd)))
        tb = col(lambda: k[k.items.two_bridge_notation], '')
        if two_bridge is None and tb: two_bridge = tuple(int(x) for x in str(tb).strip('[]').split(','))
        kb = col(lambda: [int(x) for x in k.braid_notation()], None)
        if braid is None and kb and max(abs(x) for x in kb) <= 2: braid = kb
        source = 'KnotInfo %s' % k.name
    else:
        cname = hints.get('htw') or hints.get('census') or ('knot_' + hashlib.sha1(str(link.DT_code()).encode()).hexdigest()[:8])
        crossings = len(pd); source = 'unidentified (beyond KnotInfo), named %s' % cname
    return Knot(spec=spec, name=name or cname, link=link, pd=pd, crossings=crossings, knotinfo=k, mirror=mirror,
                two_bridge=two_bridge, braid=braid, source=source)


# ----------------------------------------------------------------------------------------------------------------------
# the engine's presentation of the knot
# ----------------------------------------------------------------------------------------------------------------------
def presentation_for(k):
    """(word, strands, route, extra) the engine runs: the presentation already recorded with honest values in the
    store, else the two-bridge 4-plat, else a 3-strand braid's Markov closure, else spherogram's bridge position of
    this diagram (plat2b, whose pairings and writhe ride in `extra`)."""
    from jdb import JDB
    import modjones as mj
    db = JDB(); meta = db.knot_meta(k.name)
    if meta and meta.get('word') and db.has_honest_prefix(k.name, 1):
        extra = {}
        if meta.get('route') == 'plat2b':
            import numpy as np
            extra = {'bottom': np.asarray(meta['plat_bottom']).reshape(-1, 2).tolist(),
                     'top': np.asarray(meta['plat_top']).reshape(-1, 2).tolist(), 'writhe': int(meta['writhe'])}
        return list(meta['word']), int(meta.get('strands') or 3), meta.get('route') or 'markov', extra
    if k.two_bridge: return mj.plat_word(mj.cont_frac_odd(*k.two_bridge)), 4, 'plat', {}
    if k.braid: return list(k.braid), 3, 'markov', {}
    from bridgepres import bridge_presentation
    b = bridge_presentation(k.name, link=k.link, tries=120)          # proper bridge positions get rarer with size
    if b is None: raise LookupError("%s: no bridge position found for the diagram" % k.name)
    word, bottom, top, nb, wr = b
    return word, 2 * nb, 'plat2b', {'bottom': bottom, 'top': top, 'writhe': wr}


# ----------------------------------------------------------------------------------------------------------------------
# stages
# ----------------------------------------------------------------------------------------------------------------------
def _run(name, stage, cmd):
    os.makedirs(os.path.join(ROOT, 'out', 'pipeline'), exist_ok=True)
    log = os.path.join(ROOT, 'out', 'pipeline', '%s_%s.log' % (name, stage))
    with open(log, 'w') as f:
        r = subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT, cwd=ROOT, env=dict(os.environ, PYTHONUNBUFFERED='1'))
    if r.returncode != 0:
        tail = [l for l in open(log).read().splitlines() if 'Warn' not in l][-8:]
        print("  %s failed (exit %d); %s ends with:\n    %s" % (stage, r.returncode, os.path.relpath(log, ROOT), '\n    '.join(tail)), flush=True)
    return r.returncode == 0, log

def honest_done(k, a):
    from jdb import JDB
    return JDB().has_honest_prefix(k.name, a.honest)

def stage_honest(k, a):
    from jdb import JDB
    from import_cache import parse
    word, strands, route, extra = presentation_for(k)
    out = 'out/ladder/%s_cjones.json' % k.name; os.makedirs(os.path.join(ROOT, 'out', 'ladder'), exist_ok=True)
    jobs = str(max(1, min(3, a.procs)))
    if route == 'plat': cmd = ['--bridge', '%d %d' % k.two_bridge, '--crossings', str(k.crossings)]
    elif route == 'plat2b': cmd = ['--plat2b', k.name, '--crossings', str(max(k.crossings, len(word)))]
    else: cmd = ['--braid', ' '.join(str(x) for x in word), '--strands', str(strands), '--crossings', str(k.crossings)]
    ok, log = _run(k.name, 'honest', ['sage', '-python', 'skein/modjones.py'] + cmd + ['--nmax', str(a.honest), '--jobs', jobs, '--out', out])
    if not ok: return False
    d = json.load(open(os.path.join(ROOT, out))); db = JDB()
    db.set_knot_meta(k.name, crossings=k.crossings, route=route, word=word, strands=strands, source='pipeline: ' + k.source, spec=k.spec,
                     pd=[x for c in k.pd for x in c], knotinfo=(k.knotinfo.name if k.knotinfo is not None else ''), mirror_of_knotinfo=k.mirror,
                     two_bridge=str(list(k.two_bridge)) if k.two_bridge else '',
                     **({'plat_bottom': [x for pr in extra['bottom'] for x in pr], 'plat_top': [x for pr in extra['top'] for x in pr], 'writhe': extra['writhe']} if route == 'plat2b' else {}))
    for N in range(1, a.honest + 1):
        v = d['values'].get(str(N))
        if v is None: break
        db.put_honest(k.name, N, parse(v['J_normalised_q']), source='skein engine', seconds=v.get('seconds'))
    return db.has_honest_prefix(k.name, a.honest)

def points_done(k, a):
    """The points exist to seed rec_C's corner search: a certified rec_C makes the stage moot (the extraction adds
    points of its own depth, which lowers the store's common depth below --colours without any loss)."""
    if op_done(k, 'C'): return True
    import qholo
    # at least --points points reaching --colours, per prime.  Not points_status: that is the depth EVERY stored point
    # has, and an extraction's own points (8_9 holds 2336 at colour 239 beside 180 at 400) drag it down for good
    return all(qholo.deepest_depth(k.name, p, a.points) >= a.colours for p in qholo.PRIMES[:a.primes])

def stage_points(k, a):
    ok, _ = _run(k.name, 'points', ['sage', '-python', 'aj/qholo.py', 'precompute', k.name, '--nmax', str(a.colours), '--points', str(a.points),
                                    '--primes', str(a.primes), '--procs', str(a.procs)])
    return ok and points_done(k, a)

def op_done(k, kind):
    from jdb import JDB
    u, meta = JDB().op(k.name, kind)
    return bool(u) and bool((meta or {}).get('valid'))


def _solver_option(a):
    backend = getattr(a, 'kernel_backend', None)
    return ['--kernel-backend', backend] if backend else []


def stage_recC(k, a):
    ok, _ = _run(k.name, 'recC', ['sage', '-python', 'aj/qholo.py', 'recC', k.name, '--grow', '--max-colours', str(a.max_colours),
                                  '--max-order', str(a.max_order), '--primes', str(a.primes), '--procs', str(a.procs)]
                                  + (['--max-points', str(a.max_points)] if a.max_points else [])
                                  + _solver_option(a))
    return ok and op_done(k, 'C')

def stage_ahat(k, a):
    ok, _ = _run(k.name, 'ahat', ['sage', '-python', 'aj/qholo.py', 'ahat', k.name, '--margin-auto', '--procs', str(a.procs)]
                 + _solver_option(a))
    return ok and op_done(k, 'A')

def stage_aj(k, a):
    from jdb import JDB
    from check_aj import check, describe
    u, meta = JDB().op(k.name, 'A')
    ok, ori, q = check(k.name, u)
    if not ok: print("  POLYNOMIAL MISMATCH: A_K is not a factor of eps(Ahat) in any orientation", flush=True); return False
    text, form = describe(k.name, ori, q)
    print("  " + text, flush=True)
    if getattr(a, 'show', False):
        from pretty import pretty
        print("  " + pretty(u, 'A', 'EQ', k.name, q1=True, vars='ML', orient=ori), flush=True)
    if form == 'other': return False
    return True

DONE = {'honest': honest_done, 'points': points_done, 'recC': lambda k, a: op_done(k, 'C'), 'ahat': lambda k, a: op_done(k, 'A'), 'aj': lambda k, a: False}
RUN = {'honest': stage_honest, 'points': stage_points, 'recC': stage_recC, 'ahat': stage_ahat, 'aj': stage_aj}

def close(k, a):
    """Run the requested stages on one resolved knot; True when every one of them is done."""
    for st in a.stages:
        if st != 'aj' and DONE[st](k, a): print("  %-6s done already" % st, flush=True); continue
        if a.dry_run: print("  %-6s would run" % st, flush=True); continue
        t0 = time.time(); ok = RUN[st](k, a)
        print("  %-6s %s (%.0fs)" % (st, 'ok' if ok else 'FAILED', time.time() - t0), flush=True)
        if not ok: return False
    if a.show: show(k, a)
    return True

def show(k, a):
    """The certified operators in Garoufalidis' E, Q notation; a display, it never fails the knot."""
    from jdb import JDB
    from pretty import pretty, action_legend
    for kind in ('C', 'A'):
        try:
            u, meta = JDB().op(k.name, kind)
            if u:
                print(action_legend(kind), flush=True)
                print(pretty(u, kind, 'EQ', k.name, max_core=a.show_core), flush=True)
        except Exception as e: print("  (%s: no pretty form: %s: %s)" % (kind, type(e).__name__, e), flush=True)

def main(argv=None):
    from knot_solver import KERNEL_BACKENDS
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('specs', nargs='+', help='knots, in any of the notations the module docstring lists')
    ap.add_argument('--name', default='', help='file the (single) knot under this name instead of the canonical one')
    ap.add_argument('--procs', type=int, default=12, help='workers; each holds a 0.3 GB baseline before any work, and every pool is sized to 30%% of RAM (JR_MEM_FRAC)')
    ap.add_argument('--mem-frac', type=float, default=0.0, help='share of RAM the workers may take, passed to every stage as JR_MEM_FRAC (default 0.30)')
    ap.add_argument('--honest', type=int, default=30, help='exact colours for the certificates')
    ap.add_argument('--points', type=int, default=180); ap.add_argument('--colours', type=int, default=400); ap.add_argument('--primes', type=int, default=3)
    ap.add_argument('--max-colours', type=int, default=1200); ap.add_argument('--max-order', type=int, default=20)
    ap.add_argument('--max-points', type=int, default=0, help="rec_C's widest band per prime (0: qholo's default, 8000)")
    ap.add_argument('--kernel-backend', choices=KERNEL_BACKENDS, help='modular solver for recC and ahat (default: prefer Hologuess FLINT)')
    ap.add_argument('--stages', default=','.join(STAGES), help='comma-separated subset of %s, in this order' % ','.join(STAGES))
    ap.add_argument('--identify', action='store_true', help='resolve and print the knots, nothing else')
    ap.add_argument('--dry-run', action='store_true', help='say which stages would run')
    ap.add_argument('--show', action='store_true', help="print rec_C, Ahat and eps(Ahat) in Garoufalidis' E, Q notation (aj/pretty.py)")
    ap.add_argument('--show-core', type=int, default=60, help='with --show: abbreviate coefficient cores longer than this many terms')
    ap.add_argument('--stop-on-fail', action='store_true',
                    help='stop the queue at the first knot that fails, instead of moving on: a fix is confirmed on the knot '
                         'that exposed it before the queue continues')
    a = ap.parse_args(argv)
    a.stages = [s for s in STAGES if s in a.stages.split(',')]
    if a.mem_frac: os.environ['JR_MEM_FRAC'] = str(a.mem_frac)          # inherited by every stage's process
    if a.name and len(a.specs) > 1: ap.error('--name takes a single knot')
    ok_all = True
    for spec in a.specs:
        try: k = resolve(spec, a.name or None)
        except Exception as e: print("%s: %s" % (spec, e), flush=True); ok_all = False; continue
        print(repr(k), flush=True)
        if a.identify: continue
        ok = close(k, a); ok_all &= ok
        if not ok and a.stop_on_fail:
            rest = a.specs[a.specs.index(spec) + 1:]
            print("%s failed: stopping the queue (--stop-on-fail)%s" % (k.name, '; not run: ' + ' '.join(rest) if rest else ''), flush=True)
            break
    return 0 if ok_all else 1

if __name__ == '__main__': sys.exit(main())
