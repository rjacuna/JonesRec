"""Plat (bridge) presentations of knots for the general plat closure: a 2b-strand braid word between a bottom and a top
non-crossing pairing, from spherogram's Morse-number linear program.  Knots of bridge index 2 have the classical 4-plat
of their two-bridge fraction; the rest are searched over diagram variants (SnapPy's, KnotInfo's PD, then randomised
backtrack-and-simplify) until one Morse function is a bridge position.  Results are cached in out/bridge_presentations.json.

    sage -python skein/bridgepres.py 9_42 8_15 ...      # compute and print presentations
"""
import os, sys, json, random

CACHE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'out', 'bridge_presentations.json')

def _from_diagram(L):
    """(word, bottom, top, b, writhe) from a spherogram link whose Morse function is a bridge position, else None.
    A crossing (i, j) of the bridge diagram joins the adjacent positions min(i, j), min(i, j) + 1; the order of the pair
    is its sign (verified against the Jones polynomial of the same diagram)."""
    from spherogram.links import morse as MM
    try:
        D = MM.MorseLinkDiagram(L)
        if not D.is_bridge(): return None
        B = D.bridge()
    except Exception: return None
    if not B.is_proper(): return None
    word = [(min(i, j) + 1) * (1 if i < j else -1) for (i, j) in B.crossings]
    bottom = [[a + 1, b + 1] for (a, b) in sorted(B.bottom)]; top = [[a + 1, b + 1] for (a, b) in sorted(B.top)]
    return word, bottom, top, B.width // 2, B.link().writhe()

def bridge_presentation(name, tries=24, seed=1, use_cache=True, link=None):
    """(word, bottom, top, b, writhe) for the knot, searching diagram variants; cached under `name`.  With `link` (a
    spherogram Link) the variants start from that diagram rather than from spherogram's table entry for the name,
    which is how a knot the tables do not have (or a chosen diagram of one they do) gets a presentation."""
    cache = {}
    if use_cache and os.path.exists(CACHE):
        cache = json.load(open(CACHE))
        if name in cache: return tuple(cache[name][:3]) + tuple(cache[name][3:])
    import spherogram
    base = (lambda: spherogram.Link(link.PD_code())) if link is not None else (lambda: spherogram.Link(name))
    variants = [base()]
    try:
        from sage.knots.knotinfo import KnotInfo
        variants.append(spherogram.Link([[i for i in c] for c in getattr(KnotInfo, 'K' + name).pd_notation()]))
    except Exception: pass
    rng = random.Random(seed * 7919 + len(name))
    for t in range(tries):
        L = base(); L.backtrack(rng.randint(2, 8)); L.simplify('global'); variants.append(L)
    best = None
    for L in variants:
        r = _from_diagram(L)
        if r is not None and (best is None or r[3] < best[3] or (r[3] == best[3] and len(r[0]) < len(best[0]))): best = r
        if best is not None and best[3] <= 3 and len(best[0]) <= 12: break
    if best is None: return None
    cache[name] = list(best)
    os.makedirs(os.path.dirname(CACHE), exist_ok=True); json.dump(cache, open(CACHE, 'w'), indent=1)
    return best

if __name__ == '__main__':
    for name in sys.argv[1:]:
        r = bridge_presentation(name)
        print("%-5s %s" % (name, 'no bridge position found' if r is None else
              "b=%d writhe %+d word %s bottom %s top %s" % (r[3], r[4], r[0], r[1], r[2])))
