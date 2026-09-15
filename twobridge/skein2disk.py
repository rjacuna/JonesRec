"""
Kauffman bracket in the thickened two-punctured disk F x I, F = W \ {U, U'}, W = [0,6]x[0,2],
U = (1,1), U' = (5,1).  A closed curve on the boundary of the two-bridge ball, or any framed
link in F x I drawn with layers (0 = bottom, 1 = middle, 2 = top; higher layer is over), is a
list of closed polylines with layer labels; its bracket is an element of Z[t^±][x, x', y]:
every resolved simple loop is trivial (-t^2 - t^-2), around U (x), around U' (x'), or around
both (y).  Evaluation is a sweep in x1: cups, crossings and caps as events, the state being
a non-crossing matching of the active strands with, for each arc, the winding numbers of
(arc closed by the sweep line) around U and U'.  Pure Python, exact rational geometry.

Conventions (Le, math/0407521 1.1):  crossing = t (smoothing A) + t^{-1} (smoothing B),
trivial loop = -t^2 - t^-2, empty link = 1.  Which smoothing is A is fixed by CROSSING_SIGN
below and validated by the trefoil test in selftest().
"""
from fractions import Fraction as Fr
from collections import defaultdict
import itertools

U = (Fr(1), Fr(1)); UP = (Fr(5), Fr(1))
ETA = Fr(1, 10**6)          # the punctures are displaced west (U) / east (U') of x1 = 1, 5 by ETA

# ---------------------------------------------------------------- polynomials Z[t^±][x,x',y]
class Poly(object):
    """dict {(tpow, a, b, c): coeff} for t^tpow x^a x'^b y^c"""
    __slots__ = ('d',)
    def __init__(self, d=None):
        self.d = {k: v for k, v in (d or {}).items() if v}
    @staticmethod
    def const(c=1, tpow=0): return Poly({(tpow, 0, 0, 0): c})
    def __add__(self, o):
        d = dict(self.d)
        for k, v in o.d.items(): d[k] = d.get(k, 0) + v
        return Poly(d)
    def __sub__(self, o): return self + o.scale(-1)
    def scale(self, c): return Poly({k: c * v for k, v in self.d.items()})
    def __mul__(self, o):
        d = {}
        for k1, v1 in self.d.items():
            for k2, v2 in o.d.items():
                k = (k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2], k1[3] + k2[3])
                d[k] = d.get(k, 0) + v1 * v2
        return Poly(d)
    def is_zero(self): return not self.d
    def __repr__(self):
        if not self.d: return '0'
        parts = []
        for k in sorted(self.d):
            tp, a, b, c = k
            mon = '*'.join(s for s in ['t^%d' % tp if tp else '', 'x^%d' % a if a else '', "xp^%d" % b if b else '', 'y^%d' % c if c else ''] if s) or '1'
            parts.append('%d*%s' % (self.d[k], mon))
        return ' + '.join(parts)
    def ydeg(self): return max((k[3] for k in self.d), default=-1)
    def subs_t(self, tval):
        """specialise t to an integer (e.g. -1): returns dict {(a,b,c): coeff}"""
        d = {}
        for (tp, a, b, c), v in self.d.items():
            d[(a, b, c)] = d.get((a, b, c), 0) + v * (tval ** tp if tp >= 0 else Fr(1, tval ** (-tp)))
        return {k: v for k, v in d.items() if v}
LOOP = Poly({(2, 0, 0, 0): -1, (-2, 0, 0, 0): -1})
MON = {(0, 0): LOOP, (1, 0): Poly({(0, 1, 0, 0): 1}), (0, 1): Poly({(0, 0, 1, 0): 1}), (1, 1): Poly({(0, 0, 0, 1): 1})}
CROSSING_SIGN = 1   # weight of the 'identity' smoothing of a crossing whose over-strand rises (k -> k+1) is t^CROSSING_SIGN

# ---------------------------------------------------------------- geometry
def seg_intersection(p, q, r, s):
    """Proper intersection point of segments pq and rs (open), or None."""
    (x1, y1), (x2, y2), (x3, y3), (x4, y4) = p, q, r, s
    den = (x1 - x2) * (y3 - y4) - (y1 - y2) * (x3 - x4)
    if den == 0: return None
    tt = ((x1 - x3) * (y3 - y4) - (y1 - y3) * (x3 - x4)) / den
    uu = -((x1 - x2) * (y1 - y3) - (y1 - y2) * (x1 - x3)) / den
    if 0 < tt < 1 and 0 < uu < 1:
        return (x1 + tt * (x2 - x1), y1 + tt * (y2 - y1))
    return None

class Curve(object):
    """A closed polyline: vertices [(x1, x2)], and layers[i] = layer of segment (v[i], v[i+1])."""
    def __init__(self, verts, layers):
        assert len(verts) == len(layers)
        self.v = [(Fr(a), Fr(b)) for a, b in verts]; self.layers = list(layers)
    def segments(self):
        n = len(self.v)
        return [(self.v[i], self.v[(i + 1) % n], self.layers[i], i) for i in range(n)]

def monotone_pieces(curve, cid):
    """Cut the closed polyline at the local extrema of x1 into x1-monotone pieces.
    Returns pieces: list of dict(points=[(x1,x2)...] with increasing x1, segs=[(segindex, layer)], id).
    Also the cups (min) and caps (max) as (x1, x2, piece_a, piece_b)."""
    v = curve.v; n = len(v)
    # direction of each segment in x1
    dirs = []
    for i in range(n):
        a, b = v[i], v[(i + 1) % n]
        assert a[0] != b[0], "vertical segment %s-%s in curve %d: tilt it" % (a, b, cid)
        dirs.append(1 if b[0] > a[0] else -1)
    # extrema at vertices where direction changes
    ext = [i for i in range(n) if dirs[i - 1] != dirs[i]]
    assert len(ext) >= 2 and len(ext) % 2 == 0, (ext, dirs)
    pieces = []; cups = []; caps = []
    # walk from each extremum to the next
    for k in range(len(ext)):
        i0 = ext[k]; i1 = ext[(k + 1) % len(ext)]
        pts = [v[i0]]; segs = []
        i = i0
        while i != i1:
            segs.append((i, curve.layers[i]))
            i = (i + 1) % n
            pts.append(v[i])
        forward = dirs[i0] == 1
        if not forward:
            pts = pts[::-1]; segs = segs[::-1]
        pieces.append({'points': pts, 'segs': segs, 'id': (cid, k), 'start': i0 if forward else i1, 'end': i1 if forward else i0})
    # cups: vertices where dir goes -1 -> +1 (local min of x1); caps: +1 -> -1
    for k in range(len(ext)):
        i = ext[k]
        pa = pieces[k - 1]; pb = pieces[k]      # pieces incident to extremum ext[k]
        if dirs[i - 1] == -1 and dirs[i] == 1:
            cups.append((v[i][0], v[i][1], pa['id'], pb['id']))
        else:
            caps.append((v[i][0], v[i][1], pa['id'], pb['id']))
    return pieces, cups, caps

def x2_at(piece, x1):
    pts = piece['points']
    for j in range(len(pts) - 1):
        a, b = pts[j], pts[j + 1]
        if a[0] <= x1 <= b[0]:
            if a[0] == b[0]: return a[1]
            return a[1] + (b[1] - a[1]) * (x1 - a[0]) / (b[0] - a[0])
    raise ValueError("x1=%s outside piece %s" % (x1, piece['id']))

def bracket(curves, verbose=False):
    """Kauffman bracket of the framed link (list of Curve) in F x I, as a Poly."""
    pieces = {}; cups = []; caps = []; allsegs = []
    for cid, c in enumerate(curves):
        ps, cu, ca = monotone_pieces(c, cid)
        for p in ps:
            pieces[p['id']] = p
            for (si, layer) in p['segs']:
                a, b = c.v[si], c.v[(si + 1) % len(c.v)]
                allsegs.append((a, b, layer, p['id']))
        cups += cu; caps += ca
    # crossings: between segments of different layers
    crossings = []
    for (a, b, la, pa), (c_, d_, lb, pb) in itertools.combinations(allsegs, 2):
        if la == lb:
            X = seg_intersection(a, b, c_, d_)
            assert X is None, "same-layer crossing between pieces %s and %s at %s" % (pa, pb, X)
            continue
        X = seg_intersection(a, b, c_, d_)
        if X is None: continue
        over = pa if la > lb else pb
        crossings.append((X[0], X[1], pa, pb, over))
    events = [('cup',) + tuple(cu) for cu in cups] + [('cap',) + tuple(ca) for ca in caps] + [('cross',) + tuple(cr) for cr in crossings]
    events.append(('punc', U[0] - ETA, U[1], 'U')); events.append(('punc', UP[0] + ETA, UP[1], 'UP'))
    order = {'cup': 0, 'punc': 1, 'cross': 2, 'cap': 3}
    events.sort(key=lambda e: (e[1], order[e[0]]))
    xs = [e[1] for e in events]
    assert len(set(xs)) == len(xs), "coincident event abscissae; perturb the geometry"
    # state: tuple of arcs, each arc = (piece_lo, piece_hi, wU, wUP) meaning the strands piece_lo (lower x2) and piece_hi are connected west
    states = {(): Poly.const(1)}
    active = []          # active piece ids
    for ev in events:
        kind, x1 = ev[0], ev[1]
        if kind == 'cup':
            _, _, x2, pa, pb = ev
            # after the cup the two pieces exist; order them by x2 slightly east
            xe = x1 + Fr(1, 10**9)
            lo, hi = (pa, pb) if x2_at(pieces[pa], xe) < x2_at(pieces[pb], xe) else (pb, pa)
            active += [lo, hi]
            states = {s + ((lo, hi, 0, 0),): c for s, c in states.items()}
        elif kind == 'punc':
            _, _, x2p, which = ev
            idx = 2 if which == 'U' else 3
            pos = {pid: x2_at(pieces[pid], x1) for pid in active}
            new = {}
            for s, c in states.items():
                arcs = []
                for (lo, hi, wu, wp) in s:
                    if pos[lo] < x2p < pos[hi]:
                        if idx == 2: wu -= 1
                        else: wp -= 1
                    arcs.append((lo, hi, wu, wp))
                new[tuple(arcs)] = new.get(tuple(arcs), Poly()) + c
            states = new
        elif kind == 'cross':
            _, _, x2c, pa, pb, over = ev
            xw = x1 - Fr(1, 10**9)
            pos_w = {pid: x2_at(pieces[pid], xw) for pid in active}
            lower, upper = (pa, pb) if pos_w[pa] < pos_w[pb] else (pb, pa)
            rising = (over == lower)            # over strand goes from the lower to the upper position
            s_id = CROSSING_SIGN if rising else -CROSSING_SIGN
            new = {}
            for s, c in states.items():
                # identity smoothing: nothing changes
                key = s
                new[key] = new.get(key, Poly()) + c * Poly.const(1, s_id)
                # cup-cap smoothing: join the arcs at lower and upper, then a new arc (lower, upper)
                s2, factor = join_ends(s, lower, upper)
                s2 = s2 + ((lower, upper, 0, 0),)
                new[s2] = new.get(s2, Poly()) + c * factor * Poly.const(1, -s_id)
            states = {k: v for k, v in new.items() if not v.is_zero()}
        elif kind == 'cap':
            _, _, x2, pa, pb = ev
            xw = x1 - Fr(1, 10**9)
            lo, hi = (pa, pb) if x2_at(pieces[pa], xw) < x2_at(pieces[pb], xw) else (pb, pa)
            new = {}
            for s, c in states.items():
                s2, factor = join_ends(s, lo, hi)
                new[s2] = new.get(s2, Poly()) + c * factor
            states = {k: v for k, v in new.items() if not v.is_zero()}
            active = [p for p in active if p not in (pa, pb)]
        if verbose:
            print("  event %s at x1=%.4f: %d states, %d active" % (kind, float(x1), len(states), len(active)))
    assert list(states.keys()) == [()], states.keys()
    return states[()]

def join_ends(state, lo, hi):
    """Join the strand ends lo and hi (adjacent, lo below hi) on the east side of the sweep line:
    either closes a loop (returns the loop's monomial factor) or merges two arcs."""
    arcs = list(state)
    ia = [i for i, a in enumerate(arcs) if lo in (a[0], a[1])][0]
    ib = [i for i, a in enumerate(arcs) if hi in (a[0], a[1])][0]
    if ia == ib:
        lo_, hi_, wu, wp = arcs[ia]
        assert {lo_, hi_} == {lo, hi}
        assert abs(wu) <= 1 and abs(wp) <= 1, (wu, wp)
        del arcs[ia]
        return tuple(arcs), MON[(abs(wu), abs(wp))]
    a = arcs[ia]; b = arcs[ib]
    (a_lo, a_hi, wu_a, wp_a), (b_lo, b_hi, wu_b, wp_b) = a, b
    if a_hi == lo and b_lo == hi:            # side by side: a below b
        merged = (a_lo, b_hi, wu_a + wu_b, wp_a + wp_b)
    elif b_hi == lo and a_lo == hi:          # side by side: b below a
        merged = (b_lo, a_hi, wu_a + wu_b, wp_a + wp_b)
    elif a_lo == lo and b_lo == hi:          # nested, b inside a, joined at the lower ends: new arc (b_hi, a_hi)
        merged = (b_hi, a_hi, wu_a - wu_b, wp_a - wp_b)
    elif b_lo == lo and a_lo == hi:          # nested, a inside b
        merged = (a_hi, b_hi, wu_b - wu_a, wp_b - wp_a)
    elif a_hi == hi and b_hi == lo:          # nested, b inside a, joined at the upper ends: new arc (a_lo, b_lo)
        merged = (a_lo, b_lo, wu_a - wu_b, wp_a - wp_b)
    elif b_hi == hi and a_hi == lo:
        merged = (b_lo, a_lo, wu_b - wu_a, wp_b - wp_a)
    else:
        raise AssertionError("join_ends: unexpected configuration %s %s (%s,%s)" % (a, b, lo, hi))
    for i in sorted([ia, ib], reverse=True): del arcs[i]
    arcs.append(merged)
    return tuple(arcs), Poly.const(1)

# ---------------------------------------------------------------- self test
def selftest():
    # 1. an unknotted circle far from the punctures: -t^2 - t^-2
    c = Curve([(Fr(2), Fr(1, 2)), (Fr(3), Fr(1, 4)), (Fr(4), Fr(1, 2)), (Fr(3), Fr(3, 4))], [2, 2, 2, 2])
    print("trivial loop:", bracket([c]))
    # 2. a loop around U: x ; around both: y
    c = Curve([(Fr(1, 2), Fr(1)), (Fr(1), Fr(1, 2)), (Fr(3, 2), Fr(1)), (Fr(1), Fr(3, 2))], [2, 2, 2, 2])
    print("loop around U:", bracket([c]))
    c = Curve([(Fr(1, 2), Fr(1)), (Fr(3), Fr(1, 4)), (Fr(11, 2), Fr(1)), (Fr(3), Fr(7, 4))], [2, 2, 2, 2])
    print("loop around both:", bracket([c]))
    # 3. a trefoil as the closure of sigma_1^3 on two strands, away from the punctures:
    #    two strands from x1=2 to x1=4 crossing three times (alternating layers), closed by caps.
    pts_top = []; pts_bot = []
    verts = []; layers = []
    # strand A: starts low at x1=2, crosses up/down three times
    xs = [Fr(2), Fr(5, 2), Fr(3), Fr(7, 2), Fr(4)]
    A = [(xs[0], Fr(1, 2)), (xs[1], Fr(3, 2)), (xs[2], Fr(1, 2)), (xs[3], Fr(3, 2)), (xs[4], Fr(1, 2))]
    B = [(xs[0], Fr(3, 2)), (xs[1], Fr(1, 2)), (xs[2], Fr(3, 2)), (xs[3], Fr(1, 2)), (xs[4], Fr(3, 2))]
    # closed curve: A forward, cap at right, B backward, cap at left
    verts = A + [(Fr(9, 2), Fr(1))] + B[::-1] + [(Fr(3, 2), Fr(1))]
    # layers: A segments: over at crossing 1 (layer 2), under at 2 (0), over at 3 (2); B the opposite
    layA = [2, 0, 2, 0]; layB = [0, 2, 0, 2]
    layers = layA + [2] + layB[::-1] + [2]
    # segment (A[4] -> cap) layer irrelevant; (cap -> B[4]) irrelevant; B reversed segments: B[4]->B[3] has layer layB[3] ...
    layers = layA + [1] + [layB[3], layB[2], layB[1], layB[0]] + [1]
    c = Curve(verts, layers)
    print("closure of a 3-crossing 2-braid (trefoil):", bracket([c]))

if __name__ == '__main__':
    selftest()
