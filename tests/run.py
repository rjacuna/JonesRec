"""The JonesRec test suite.

    sage -python tests/run.py                      # the default pass
    sage -python tests/run.py --colours 12 --seconds 120 --knots 6_1,7_2
    sage -python tests/run.py --quick              # unit checks only, no external verifier

Nine layers, cheapest first:

  unit       the solver's polynomial arithmetic and grouped storage (aj/test_pmbasis.py)
  solver     the general q-holonomic solver on sequences built from powers of q, with no knot anywhere near it, plus
             the band predictor's calibration against the certified operators (aj/test_qhsolve.py)
  pipeline   the knot resolver: every accepted notation of one knot lands on one canonical name with the right
             presentation hints, links and composites are refused, SkeinA on a supplied diagram agrees with its
             table (aj/test_pipeline.py)
  exact      the identities that define the recoupling calculus, symbolically over Q(A): for the colours covered each
             one is a theorem (skein/test_identities_exact.py)
  points     the same identities through the fast engine's own code paths, at points of a finite field, plus the plat
             closures against the braid closure (skein/test_identities.py)
  sharp      the layer of the engine that ties a run to the Lean theorems: stored colours inside Le's centred
             window, the point filter against EngineGeneric, the run certificate and its all-points / lift checks,
             crt_lift against Lean's crtPair (skein/test_sharp.py; the Lean part is skipped with --skip-lean)
  mstrand    the point filter for closures with any number of bridges b: generic_K(N, b) contains every quantum
             integer the plat engine touches for b = 2..5, each route filters with its own b, and the one-bridge
             plat (the unknot, b = 1) evaluates to Delta_n (skein/test_mstrand.py)
  external   stored colours against Sage's colored_jones_polynomial and against the exact Q(A) engine
             (skein/test_external.py)
  lean       the fast engine against its executable Lean specification, number for number at a point of GF(65537):
             lean/JonesRec/Engine/Algorithm.lean defines the whole per-colour computation and proves its
             optimisations; this layer checks that the Python computes the same values (skein/test_lean_engine.py)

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
ap.add_argument('--skip-lean', action='store_true', help='skip the comparisons with Lean (engine specification, crtPair; they need the Lean toolchain)')
a = ap.parse_args()
cols = [str(n) for n in range(1, a.colours + 1)]

layers = [('unit', ['aj/test_pmbasis.py']), ('solver', ['aj/test_qhsolve.py']), ('pipeline', ['aj/test_pipeline.py'])]
if not a.quick:
    layers += [('exact', ['skein/test_identities_exact.py'] + cols),
               ('points', ['skein/test_identities.py'] + cols),
               ('sharp', ['skein/test_sharp.py'] + (['--skip-lean'] if a.skip_lean else [])),
               ('mstrand', ['skein/test_mstrand.py'])]
    if not a.skip_external:
        layers += [('external', ['skein/test_external.py', '--seconds', str(a.seconds), '--knots', a.knots])]
    if not a.skip_lean:
        layers += [('lean', ['skein/test_lean_engine.py'])]

fails = []
for name, cmd in layers:
    t = time.time()
    r = subprocess.run(['sage', '-python'] + cmd, cwd=ROOT, capture_output=True, text=True)
    out = '\n'.join(l for l in (r.stdout + r.stderr).splitlines() if 'Warning' not in l and 'warn' not in l.lower())
    # grade on the exit code and explicit failure words.  'False' as a substring used to fail a layer, which
    # meant a test could not legitimately print a False anywhere -- and a silent test passed by saying nothing.
    bad = r.returncode != 0 or 'FAILED' in out or 'DIFFERS' in out or 'SOME IDENTITIES FAILED' in out
    print("[%-8s] %-7s %5.0fs   %s" % (name, 'FAIL' if bad else 'ok', time.time() - t,
                                       out.strip().splitlines()[-1][:90] if out.strip() else ''))
    if bad:
        fails.append(name)
        for line in out.strip().splitlines()[-12:]: print("             " + line[:150])
print("\n%s" % ("all layers pass" if not fails else "FAILED: " + ', '.join(fails)))
sys.exit(1 if fails else 0)
