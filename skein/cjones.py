#!/usr/bin/env sage -python
"""Coloured Jones polynomials from the skein theory (recoupling), for a knot given as a
braid word (Markov closure) or as a 4-plat (two-bridge knots, the fast route).

    sage -python cjones.py --braid "1 -2 1 -2" --strands 3 --nmax 8
    sage -python cjones.py --plat "1 1 2" --nmax 20            # continued fraction of p/q, SkeinA convention
    sage -python cjones.py --knot 4_1 --nmax 12                 # looks up SkeinA's data/braids_min.txt

Output: for each N, J_K(N) in Le's normalisation (unknot = [N], variable A, q = A^-4), and the
normalised polynomial J_K(N)/[N] in q (Sage's colored_jones_polynomial convention), as JSON.
"""
import sys, json, time, argparse, os
from recoupling import *
from sage.all import LaurentPolynomialRing, QQ

ap = argparse.ArgumentParser()
ap.add_argument('--braid', help='braid word, letters ±k')
ap.add_argument('--strands', type=int)
ap.add_argument('--plat', help='odd-length continued fraction of p/q for the 4-plat sigma_2^c1 sigma_1^-c2 ...')
ap.add_argument('--knot', help='name in SkeinA data/braids_min.txt')
ap.add_argument('--bridge', help='two-bridge knot name (3_1 .. 8_14) or "p q": the 4-plat route')
ap.add_argument('--validate', action='store_true', help='compare all two-bridge knots with Sage for N=2,3')
ap.add_argument('--nmax', type=int, default=6)
ap.add_argument('--out')
args = ap.parse_args()

BRIDGE = {"3_1": (3, 1), "4_1": (5, 2), "5_1": (5, 1), "5_2": (7, 3), "6_1": (9, 2), "6_2": (11, 3), "6_3": (13, 5),
          "7_1": (7, 1), "7_2": (11, 2), "7_3": (13, 3), "7_4": (15, 4), "7_5": (17, 7), "7_6": (19, 7), "7_7": (21, 8),
          "8_1": (13, 2), "8_2": (17, 3), "8_3": (17, 4), "8_4": (19, 5), "8_6": (23, 10), "8_7": (23, 9), "8_8": (25, 9),
          "8_9": (25, 7), "8_11": (27, 10), "8_12": (29, 12), "8_13": (29, 11), "8_14": (31, 12)}
def cont_frac_odd(p, q):
    cs = []
    a, b = p, q
    while b: c, r = divmod(a, b); cs.append(c); a, b = b, r
    if len(cs) % 2 == 0: cs = cs[:-1] + [cs[-1] - 1, 1]
    return cs
def plat_writhe(word, m=4):
    """Writhe of the plat closure with the knot's orientation (strands run in both directions)."""
    # trace the closed curve: positions 1..m at the top, caps (1,2),(3,4).. top and bottom
    # build the permutation and the orientation of each (letter index, position) segment
    L = len(word)
    # strand identity: follow positions through the braid: pos_after(letter, pos)
    def step(pos, letter):
        k = abs(letter)
        if pos == k: return k + 1
        if pos == k + 1: return k
        return pos
    orient = {}   # (level i in 0..L, position) -> +1 (downward) / -1 (upward); level i = between letter i-1 and i
    visited = set()
    pos = 1; level = 0; d = +1        # start at the top of position 1 going down
    start = (level, pos, d)
    while (level, pos, d) not in visited:
        visited.add((level, pos, d))
        orient[(level, pos)] = d
        if d == 1:
            if level == L:               # bottom cap: turn around to the partner
                pos = pos + 1 if pos % 2 == 1 else pos - 1; d = -1
            else:
                pos = step(pos, word[level]); level += 1
        else:
            if level == 0:               # top cap
                pos = pos + 1 if pos % 2 == 1 else pos - 1; d = +1
            else:
                level -= 1; pos = step(pos, word[level])
    assert len(orient) == m * (L + 1), "plat closure is a link, not a knot"
    w = 0
    for i, letter in enumerate(word):
        k = abs(letter)
        o1 = orient[(i, k)]; o2 = orient[(i, k + 1)]
        w += (1 if letter > 0 else -1) * (1 if o1 == o2 else -1)
    return w

def plat_word(cf):
    w = []
    for i, c in enumerate(cf):
        gen = 2 if i % 2 == 0 else 1
        sgn = 1 if i % 2 == 0 else -1
        w += [sgn * gen if c > 0 else -sgn * gen] * abs(c)
    return w

word = None; m = None; route = None
if args.validate:
    from sage.all import Knot, BraidGroup
    braids = {}
    for line in open(os.path.expanduser('~/Projects/SkeinA/data/braids.txt')):
        if line.startswith('#'): continue
        parts = line.split(); braids[parts[0]] = [int(x) for x in parts[2:]]
    Rq = LaurentPolynomialRing(QQ, 'q'); qv = Rq.gen()
    for name, (p, q) in BRIDGE.items():
        wd = plat_word(cont_frac_odd(p, q)); w = plat_writhe(wd)
        B = BraidGroup(max(abs(x) for x in braids[name]) + 1); K = Knot(B(braids[name]))
        verdict = []
        for N in (2, 3):
            col = N - 1
            J = (-1) ** col * plat_closure(wd, 4, col) * framing_factor(col, w)
            P = to_laurent(J / qint(N)); Pq = Rq(0)
            for e, c in P.dict().items(): Pq += c * qv ** (-e // 4)
            ref = K.colored_jones_polynomial(N)
            rd = ref.dict() if hasattr(ref, 'dict') else {0: ref}
            refq = sum(QQ(c) * qv ** int(e) for e, c in rd.items()); refm = sum(QQ(c) * qv ** (-int(e)) for e, c in rd.items())
            ok = 'equal' if Pq == refq else ('mirror' if Pq == refm else 'DIFFERENT')
            verdict.append("N=%d %s" % (N, ok))
        print("%s = b(%d,%d) cf %s writhe %d: %s" % (name, p, q, cont_frac_odd(p, q), w, ', '.join(verdict)), flush=True)
    raise SystemExit
if args.bridge:
    if args.bridge in BRIDGE: p_, q_ = BRIDGE[args.bridge]
    else: p_, q_ = [int(x) for x in args.bridge.split()]
    word = plat_word(cont_frac_odd(p_, q_)); m = 4; route = 'plat'
elif args.plat:
    cf = [int(x) for x in args.plat.split()]
    word = plat_word(cf); m = 4; route = 'plat'
elif args.braid:
    word = [int(x) for x in args.braid.split()]; m = args.strands or (max(abs(x) for x in word) + 1); route = 'markov'
elif args.knot:
    for line in open(os.path.expanduser('~/Projects/SkeinA/data/braids_min.txt')):
        if line.startswith(args.knot + ' '):
            parts = line.split(); word = [int(x) for x in parts[2:]]; m = max(abs(x) for x in word) + 1; route = 'markov'
    if word is None: raise SystemExit("knot not found")
w = plat_writhe(word) if route == 'plat' else sum(1 if l > 0 else -1 for l in word)
Rq = LaurentPolynomialRing(QQ, 'q'); qv = Rq.gen()
res = {}
for N in range(1, args.nmax + 1):
    t0 = time.time()
    col = N - 1
    val = plat_closure(word, m, col) if route == 'plat' else markov_closure(word, m, col)
    J = (-1) ** col * val * framing_factor(col, w)          # Le's normalisation, 0-framed
    JL = to_laurent(J)
    P = to_laurent(J / qint(N))                              # = J/[N], a Laurent polynomial in A^4
    # rewrite in q = A^-4
    Pq = Rq(0)
    for e, c in P.dict().items():
        assert e % 4 == 0, (e, P)
        Pq += c * qv ** (-e // 4)
    res[N] = {'J_le_A': str(JL), 'J_normalised_q': str(Pq), 'seconds': round(time.time() - t0, 2)}
    print("N=%2d  (%.2fs)  J/[N] in q: %s" % (N, time.time() - t0, str(Pq)[:150]), flush=True)
if args.out:
    json.dump({'word': word, 'strands': m, 'route': route, 'writhe': w, 'values': res}, open(args.out, 'w'), indent=1)
