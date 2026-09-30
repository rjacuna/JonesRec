"""aj/pretty.py: the cyclotomic stripping on constructed products, known printed forms, and the round trip -- every
stored operator in out/qholo printed and read back (parse) equal to the stored one, in the ascii, unicode and latex
styles, in Garoufalidis' Q and in the stored x, gauge-normalised, and at q = 1 (per L-coefficient, and factored as a
whole over Z[M, L] when Sage is there).

    sage -python aj/test_pretty.py                   # everything (the largest operators take a few minutes)
    sage -python aj/test_pretty.py --max-terms 5000  # the operators up to 5000 q-monomials (tests/run.py's unit layer)
    python3 aj/test_pretty.py                        # without Sage: the pure-Python paths only
"""
import sys, os, glob, json, time, argparse, random
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, '..'))
sys.path.insert(0, HERE)
from pretty import (pretty, parse, parse_op, parse_eps, from_json, load, eps, to_Q, normalise, Factored, cyclotomic,
                    strip_cyclotomic, pmul, ppow, sage_available)

ap = argparse.ArgumentParser()
ap.add_argument('--max-terms', type=int, default=0, help='only operators with at most this many q-monomials (0: all)')
ap.add_argument('--all-styles-max', type=int, default=60000, help='unicode and latex round trips up to this size (ascii: all)')
ap.add_argument('--whole-max', type=int, default=12000, help='whole eps factorisation (Sage) up to this size')
a = ap.parse_args()
SAGE = sage_available()

fails = []
def check(label, cond, detail=''):
    print("  %-44s %s  %s" % (label, 'ok' if cond else 'FAILED', detail), flush=True)
    if not cond: fails.append(label)

t0 = time.time()
# ---- units -----------------------------------------------------------------------------------------------------------
check('cyclotomic polynomials', cyclotomic(1) == (-1, 1) and cyclotomic(6) == (1, -1, 1) and cyclotomic(12) == (1, 0, -1, 0, 1)
      and cyclotomic(15) == (1, -1, 0, 1, -1, 1, 0, -1, 1))
def phi_at(n, a, b): return {(k * a, k * b): v for k, v in enumerate(cyclotomic(n)) if v}
rng = random.Random(7)
core = {(0, 0): 3, (1, 0): 1, (2, 1): -2, (0, 2): 5, (3, 3): 1, (1, 2): -1}           # 3 + q - 2q^2Q + 5Q^2 + ...
want = {((1, 2), 1): 2, ((2, 1), 3): 1, ((-1, 1), 1): 1, ((1, 0), 2): 1, ((1, 0), 6): 1, ((3, 1), 2): 1}
f = dict(core)
for ((x, y), n), e in want.items(): f = pmul(f, ppow(phi_at(n, x, y), e))
f = {(i + 4, j + 1): -6 * c for (i, j), c in f.items()}                                # a unit, a monomial, content 6
cyc, rest = strip_cyclotomic({k: c for k, c in f.items()})
check('strip_cyclotomic finds constructed factors', all(cyc.get(k, 0) >= e for k, e in want.items()), str(sorted(cyc.items())))
F = Factored(f, 'binomial')
check('Factored expands back', F.expand() == f, 'content %d, monomial %s, sign %d' % (F.content, F.mono, F.sign))
u_syn = {(1, j, i): c for (i, j), c in f.items()}; u_syn.update({(0, 0, 0): 1, (0, 1, 2): -1})
for sty in ('ascii', 'unicode', 'latex'):
    txt = pretty(u_syn, 'C', sty, 'syn', factor='binomial')
    check('constructed operator round trip (%s)' % sty, parse_op(txt, 'C') == u_syn)
check('Phi_n printed when it does not merge', 'Φ₃(q²Q)' in pretty(u_syn, 'C', 'EQ', factor='binomial'))
t13 = pretty({(0, 0, 0): 1, (0, 0, 3): 1, (1, 0, 0): 1, (1, 1, 0): -1, (1, 1, 2): -1, (1, 1, 4): -1}, 'C', 'EQ', lines=False)
check('(1 + m^k), (1 - m^k) merge their Phi_d', t13 == 'Ĉ = (1 - Φ₃(q)Q)E + (1 + q³)' or t13 == 'Ĉ = (1 - (1 + q² + q⁴)Q)E + (1 + q³)', t13)
if SAGE:
    g = pmul(pmul({(0, 0): 1, (1, 0): 2, (1, 1): 1}, {(0, 0): 1, (1, 1): -1, (3, 2): -1}), phi_at(1, 1, 2))
    Fg = Factored(g, 'full')
    check('Sage splits the rest into its factors', len(Fg.others) == 2 and Fg.expand() == g, str(Fg.others))
    txt = pretty({(2, j, i): c for (i, j), c in g.items()}, 'C', 'ascii', factor='full')
    check('round trip with Sage factors', parse_op(txt, 'C') == {(2, j, i): c for (i, j), c in g.items()}, txt.replace('\n', ' '))

# ---- known forms -----------------------------------------------------------------------------------------------------
u31, _ = load('3_1', 'A'); c31, _ = load('3_1', 'C'); c52, _ = load('5_2', 'C')
A31 = ("Â(3_1) =\n    (1 - q²Q)(1 - qQ²)E²\n  - q(1 - q²Q²)(1 - qQ + q²(1 - q)Q² - q³Q³ + q⁴Q⁴)E\n  - q³Q³(1 - Q)(1 - q³Q²)")
p31 = pretty(u31, 'A', 'EQ', '3_1'); check('Ahat(3_1) printed', p31 == A31, '' if p31 == A31 else '\n' + p31)
check('rec_C(3_1) = E + q^2 Q', pretty(c31, 'C', 'EQ', '3_1', lines=False) == 'Ĉ(3_1) = E + q²Q')
check('rec_C(5_2) printed', pretty(c52, 'C', 'ascii', '5_2', lines=False) == 'recC(5_2) = E^2 + q^3*Q*(1 + q - q^2*Q + q^4*Q^2)*E + q^6*Q^2*(1 - q*Q)')
check('Ahat(3_1), x-convention', parse_op(pretty(u31, 'A', 'ascii', convention='x'), 'A', 'x') == u31)
e31 = eps(u31, (1, -1))
check('eps(Ahat(3_1)) per L-coefficient', parse_eps(pretty(u31, 'A', 'EQ', q1=True, vars='ML', orient=(1, -1), whole=False)) == e31)
if SAGE:
    w = pretty(u31, 'A', 'EQ', '3_1', q1=True, vars='ML', orient=(1, -1))
    check('eps(Ahat(3_1)) = (L-1)(M^6 L+1)(M-only)', w == 'ε(Â(3_1)) = (L - 1)(M⁶L + 1)(1 - M²)(1 - M⁴)', w)
try:
    us, _ = load('3_1', 'A', 'store'); check('store and JSON agree (3_1)', us == u31)
except Exception as ex: print("  (store not readable here: %s)" % ex)

if SAGE:                                  # max_core abbreviates the cores Sage factoring leaves (factor='auto')
    u62, _ = load('6_2', 'A')
    w = pretty(u62, 'A', 'EQ', '6_2', max_core=40)
    check('max_core abbreviates factored cores (6_2)', '138 terms' in w and len(w) < 3000, '%d chars' % len(w))

# ---- every stored operator -------------------------------------------------------------------------------------------
files = sorted(glob.glob(os.path.join(ROOT, 'out', 'qholo', '*.json')), key=os.path.getsize)
n_ops = 0
for fn in files:
    knot, kk = os.path.basename(fn)[:-5].rsplit('_', 1); kind = 'A' if kk == 'ahat' else 'C'
    u = from_json(json.load(open(fn)))
    if a.max_terms and len(u) > a.max_terms: continue
    t = time.time(); n_ops += 1; bad = []
    styles = ('ascii', 'unicode', 'latex') if len(u) <= a.all_styles_max else ('ascii',)
    for sty in styles:
        if parse_op(pretty(u, kind, sty, knot, factor='binomial'), kind) != u: bad.append(sty)
    if SAGE and len(u) <= 4000 and parse_op(pretty(u, kind, 'unicode', knot, factor='full'), kind) != u: bad.append('full')
    if len(u) <= a.all_styles_max:
        if parse_op(pretty(u, kind, 'ascii', convention='x', factor='binomial'), kind, 'x') != u: bad.append('x')
        un, (s, sh) = normalise(u, kind)
        if parse_op(pretty(u, kind, 'unicode', knot, norm=True, factor='binomial'), kind) != un: bad.append('norm')
    ep = eps(u)
    if parse_eps(pretty(u, kind, 'unicode', q1=True, vars='ML', whole=False, factor='binomial')) != ep: bad.append('q1 ML')
    if parse_eps(pretty(u, kind, 'latex', q1=True, vars='QE', whole=False, factor='binomial')) != ep: bad.append('q1 QE')
    if SAGE and len(u) <= a.whole_max and parse_eps(pretty(u, kind, 'ascii', q1=True, vars='ML')) != ep: bad.append('q1 whole')
    check('%s %s (%d terms)' % (knot, 'Ahat' if kind == 'A' else 'rec_C', len(u)), not bad,
          '%.1fs %s' % (time.time() - t, ('bad: ' + ','.join(bad)) if bad else ''))
print("%d stored operators round-tripped; %.0fs; %s" % (n_ops, time.time() - t0, 'ALL OK' if not fails else 'FAILED: ' + ', '.join(fails)))
sys.exit(1 if fails else 0)
