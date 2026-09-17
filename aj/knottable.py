"""Knot catalogue for the engine: Rolfsen knots 3_1..9_49 from the KnotInfo database (Sage's optional database_knotinfo),
with the presentation the skein engine can run fast: the 4-plat of a two-bridge knot (bridge index 2, from KnotInfo's
two-bridge fraction) or the Markov closure of a 3-strand braid (braid index 3).  Knots with bridge index 3 and braid
index >= 4 have no fast route in the engine and are reported as unsupported.  A presentation already recorded in the
store (with honest values computed from it) takes precedence, so a knot's data stays internally consistent.

    sage -python aj/knottable.py            # list the catalogue and the store's status per knot
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'skein'))

def catalogue(max_crossings=9):
    from sage.all import ZZ
    from sage.knots.knotinfo import KnotInfo
    import modjones as mj
    rows = []
    for k in KnotInfo:
        if not k.is_knot() or k.crossing_number() < 3 or k.crossing_number() > max_crossings: continue
        name = k.name[1:]                                   # 'K7_4' -> '7_4'
        cr = int(k.crossing_number()); bri = int(k.braid_index()); brd = int(k[k.items.bridge_index])
        tb = k[k.items.two_bridge_notation]; braid = [int(x) for x in k.braid_notation()]
        if brd == 2 and tb:
            pq = [int(x) for x in str(tb).strip('[]').split(',')]; word = mj.plat_word(mj.cont_frac_odd(pq[0], pq[1])); route, strands = 'plat', 4
        elif bri == 3: word, route, strands = braid, 'markov', 3
        else: word, route, strands = braid, 'unsupported', bri
        rows.append({'knot': name, 'crossings': cr, 'braid_index': bri, 'bridge_index': brd, 'two_bridge': tb, 'braid': braid, 'route': route, 'word': word, 'strands': strands})
    return rows

def presentation(knot, rows=None):
    """(word, strands, route) for the engine: the store's recorded presentation if honest values exist, else KnotInfo's."""
    from jdb import JDB
    meta = JDB().knot_meta(knot)
    if meta and meta.get('word') and JDB().honest(knot): return list(meta['word']), int(meta.get('strands') or 3), meta.get('route') or 'markov'
    for r in (rows or catalogue()):
        if r['knot'] == knot: return r['word'], r['strands'], r['route']
    raise KeyError(knot)

if __name__ == '__main__':
    from jdb import JDB
    import qholo
    db = JDB(); rows = catalogue(); by = {}
    for r in rows:
        uC, aC = db.op(r['knot'], 'C'); uA, aA = db.op(r['knot'], 'A'); NJ = len(db.honest(r['knot']))
        st = qholo.points_status(r['knot'], qholo.PRIMES[:3]) if NJ else {}
        print("%-5s %d cr  bridge %d  braid %d  %-11s honest N<=%-3d recC %-5s recA %-5s points %s" % (
            r['knot'], r['crossings'], r['bridge_index'], r['braid_index'], r['route'], NJ, 'yes' if uC and aC.get('valid') else '-', 'yes' if uA and aA.get('valid') else '-', {p: v for p, v in st.items() if v[1]}))
        by[r['route']] = by.get(r['route'], 0) + 1
    print('routes:', by)
