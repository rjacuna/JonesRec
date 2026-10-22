"""The JonesRec test suite.

    sage -python tests/run.py                      # the default pass
    sage -python tests/run.py --colours 12 --seconds 120 --knots 6_1,7_2
    sage -python tests/run.py --quick              # unit checks only, no external verifier

Twelve layers, cheapest first:

  unit       the solver's polynomial arithmetic and grouped storage (aj/test_pmbasis.py); the runtime fix of
             ore_algebra 0.5's q-case right_factors used by minimality: two regressions (one with a class
             of dimension 3), 0.5's doctests, a stress sample of known q-hypergeometric right factors including
             classes of dimension > 1, the q in {2, 3, 5} guard (aj/test_ore_patch.py); minimality's windows:
             a nonzero value counts only past the last power-of-g root of tc(Q) (aj/test_certify_window.py)
  pretty     the E, Q pretty-printer: cyclotomic factors found exactly, known printed forms, and every stored operator
             up to 5000 q-monomials printed in each style and read back equal (aj/test_pretty.py; run it without
             --max-terms for all of them)
  solver     the general q-holonomic solver on sequences built from powers of q, with no knot anywhere near it, plus
             the band predictor's calibration against the certified operators (aj/test_qhsolve.py)
  pipeline   the knot resolver: every accepted notation of one knot lands on one canonical name with the right
             presentation hints, links and composites are refused, SkeinA on a supplied diagram agrees with its
             table (aj/test_pipeline.py)
  tlrank     the tensor model of the Temperley-Lieb category is faithful on non-crossing matchings, the numeric
             side of the Lean isomorphism matchCat ~ tensorCat: over F_p, for n + m <= 8, the images of all
             non-crossing matchings (built from the Lean generators cupP / capP, equal to the arc-product state sum)
             have rank Catalan at A of orders 1..24, 30, 40, 48 (delta = 0, +-1, +-sqrt 2, +-2, [k] = 0) and in
             characteristic 2, 3, 5; the lead-label triangularity of the Lean proof; the closure of the image of a
             matching is delta^ncl (skein/test_tl_rank.py)
  exact      the identities that define the recoupling calculus, symbolically over Q(A): for the colours covered each
             one is a theorem (skein/test_identities_exact.py)
  points     the same identities through the fast engine's own code paths, at points of a finite field, plus the plat
             closures against the braid closure (skein/test_identities.py)
  sharp      the layer of the engine that ties a run to the Lean theorems: stored colours inside Le's centred
             window, the point filter against EngineGeneric, the run certificate and its all-points / lift checks,
             crt_lift against Lean's crtPair (skein/test_sharp.py; the Lean part is skipped with --skip-lean)
  mstrand    braids on any number of strands m, evaluated as nested 2m-plats: the point filter generic_K(N, b)
             contains every quantum integer the plat engine touches and Lean's platGenOrder; the sparse plat engine
             (recurrence and direct 6j families) equals the dense one and the 3-strand engine; stored runs reproduce on
             2, 4 and 5 strands; the m-strand window, genericity and bound mirrors against the Lean definitions
             (Recon/CheckMStrand.lean); --certify on m != 3 strands (pipeline_sound_sharpM, the per-run Lean check)
             end to end, with its refusals (skein/test_mstrand.py; the Lean parts are skipped with --skip-lean)
  plat       plat closures with any non-crossing cups and caps, on the way to certification: the plat data (writhe
             by the orientation walk against every stored and cached presentation, antiparallel letters, circles of
             the pairings, the plat parity), the cup-cap word Eword against an exact state sum, the plat window and
             bound mirrors on every stored plat colour, the engine mirror (--engine-mirror: every plat on the sparse
             engine with the direct 6j families, Lean's EngineP; bit for bit the 4-plat engine), --certify refused on
             the plat routes, and the plat data against Lean's Engine/Plat/Data.lean and Recon/Le/StatesP.lean
             (skein/test_plat_cert.py; the Lean part is skipped with --skip-lean)
  mincert    minimality certificates (aj/mincert.py) for 3_1, 4_1, 7_4 at q = 2, each re-derived by the independent
             checker aj/mincert_check.py (which shares no code with the generator)
  external   stored colours against Sage's colored_jones_polynomial and against the exact Q(A) engine
             (skein/test_external.py)
  lean       the engines against their executable Lean specifications, number for number: the 3-strand engine at a
             point of GF(65537) and through the --certify path at 31-bit certification primes
             (lean/JonesRec/Engine/Algorithm.lean defines the whole per-colour computation and proves its
             optimisations), and the general plat engine -- dense, sparse with direct and with recurrence 6j families
             -- against EngineP.jones (lean/JonesRec/Engine/Plat/Algorithm.lean, the engine the m-strand theorems
             are about) on 4-, 6- and 8-plats at certification points and at points where q has order
             platGenOrder - 1, platGenOrder, platGenOrder + 1 (skein/test_lean_engine.py)

The external layer is the one that needs a budget: Sage's implementation is exponentially slower than ours, so beyond
about six colours on a two-bridge knot -- and at all on 7_4 -- it cannot answer within any sensible time.  --seconds is
its per-colour allowance and --knots restricts which knots it is asked about; the other layers do not depend on it.
"""
import sys, os, subprocess, time, argparse
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

ap = argparse.ArgumentParser()
ap.add_argument('--colours', type=int, default=6, help='highest colour for the identity layers')
ap.add_argument('--seconds', type=int, default=20, help='per-colour budget for the external verifier')
ap.add_argument('--knots', default='3_1,4_1,5_1,5_2,6_1', help='knots the external verifier is asked about')
ap.add_argument('--quick', action='store_true', help='unit checks only')
ap.add_argument('--skip-external', action='store_true')
ap.add_argument('--skip-lean', action='store_true', help='skip the comparisons with Lean (engine specifications, crtPair, window mirrors, per-run checks; they need the Lean toolchain)')
a = ap.parse_args()
cols = [str(n) for n in range(1, a.colours + 1)]

layers = [('unit', [['aj/test_pmbasis.py'], ['aj/test_ore_patch.py'], ['aj/test_certify_window.py'], ['aj/test_mincert_cofactor.py'], ['aj/test_reduce_window.py'], ['aj/test_reduce_search.py'], ['aj/test_reduce_sage.py'], ['aj/test_ann_cert.py'], ['aj/test_telescoping.py'], ['aj/test_knot_sum.py'], ['aj/test_knot_hypergeom.py'], ['aj/test_habiro_source.py'], ['aj/test_multitelescoping.py'], ['aj/test_rational_identity.py']]), ('pretty', ['aj/test_pretty.py', '--max-terms', '5000']),
          ('solver', ['aj/test_qhsolve.py']), ('pipeline', ['aj/test_pipeline.py'])]
if not a.quick:
    layers += [('tlrank', ['skein/test_tl_rank.py']),
               ('exact', ['skein/test_identities_exact.py'] + cols),
               ('points', ['skein/test_identities.py'] + cols),
               ('sharp', ['skein/test_sharp.py'] + (['--skip-lean'] if a.skip_lean else [])),
               ('mstrand', ['skein/test_mstrand.py'] + (['--skip-lean'] if a.skip_lean else [])),
               ('plat', ['skein/test_plat_cert.py'] + (['--skip-lean'] if a.skip_lean else [])),
               ('mincert', [['aj/mincert.py', '3_1', '4_1', '7_4', '--q', '2', '--tag', '_test'],
                            ['aj/mincert_check.py'] + ['out/mincert/%s_g2_test.json' % k for k in ('3_1', '4_1', '7_4')]])]
    if not a.skip_external:
        layers += [('external', ['skein/test_external.py', '--seconds', str(a.seconds), '--knots', a.knots])]
    if not a.skip_lean:
        layers += [('lean', ['skein/test_lean_engine.py'])]

fails = []
for name, cmd in layers:
    t = time.time()
    out = ''; bad = False
    for c in (cmd if isinstance(cmd[0], list) else [cmd]):          # a layer may run several scripts
        r = subprocess.run(['sage', '-python'] + c, cwd=ROOT, capture_output=True, text=True)
        o = '\n'.join(l for l in (r.stdout + r.stderr).splitlines() if 'Warning' not in l and 'warn' not in l.lower())
        # grade on the exit code and explicit failure words.  'False' as a substring used to fail a layer, which
        # meant a test could not legitimately print a False anywhere -- and a silent test passed by saying nothing.
        bad = bad or r.returncode != 0 or 'FAILED' in o or 'DIFFERS' in o or 'SOME IDENTITIES FAILED' in o
        out = (out + '\n' + o).strip()
    print("[%-8s] %-7s %5.0fs   %s" % (name, 'FAIL' if bad else 'ok', time.time() - t,
                                       out.strip().splitlines()[-1][:90] if out.strip() else ''))
    if bad:
        fails.append(name)
        for line in out.strip().splitlines()[-12:]: print("             " + line[:150])
print("\n%s" % ("all layers pass" if not fails else "FAILED: " + ', '.join(fails)))
sys.exit(1 if fails else 0)
