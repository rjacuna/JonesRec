"""Plat (bridge) presentations of knots for the general plat closure: a 2b-strand braid word between a bottom and a top
non-crossing pairing, from spherogram's Morse-number linear program.  Knots of bridge index 2 have the classical 4-plat
of their two-bridge fraction; the rest are searched over diagram variants (SnapPy's, KnotInfo's PD, then randomised
backtrack-and-simplify) until one Morse function is a bridge position. The source
tree ships known presentations. New searches are cached in out/.

    sage -python skein/bridgepres.py 9_42 8_15 ...      # compute and print presentations
"""
import sys, json, random, sqlite3
from contextlib import closing
from pathlib import Path

CACHE = Path(__file__).resolve().parents[1] / 'out' / 'jonesrec.sqlite'
BUILTIN = Path(__file__).with_name('data') / 'bridge_presentations.sqlite3'


def _decode(row):
    word, bottom, top, bridges, writhe = row
    return json.loads(word), json.loads(bottom), json.loads(top), bridges, writhe


def bundled_presentations():
    """Return the named presentations shipped with the evaluator."""
    with closing(sqlite3.connect(BUILTIN.as_uri()+'?mode=ro&immutable=1',uri=True)) as db:
        return {name:_decode(row) for name,*row in db.execute(
            'SELECT knot, word, bottom, top, bridges, writhe FROM bridge_presentations ORDER BY knot')}


def _lookup(path,name):
    if not path.is_file():
        return None
    with closing(sqlite3.connect(path.resolve().as_uri()+'?mode=ro',uri=True)) as db:
        if db.execute("SELECT 1 FROM sqlite_master WHERE name='bridge_presentations'").fetchone():
            row = db.execute('SELECT word, bottom, top, bridges, writhe FROM bridge_presentations WHERE knot=?',
                             (name,)).fetchone()
            if row is not None:
                return _decode(row)
    return None


def _remember(name,presentation):
    CACHE.parent.mkdir(parents=True,exist_ok=True)
    with closing(sqlite3.connect(CACHE,timeout=30)) as db, db:
        db.executescript("""
            CREATE TABLE IF NOT EXISTS bridge_presentations (
                knot TEXT PRIMARY KEY, word TEXT NOT NULL, bottom TEXT NOT NULL,
                top TEXT NOT NULL, bridges INTEGER NOT NULL CHECK (bridges > 0), writhe INTEGER NOT NULL
            ) WITHOUT ROWID;
            CREATE TRIGGER IF NOT EXISTS bridge_presentations_no_update BEFORE UPDATE ON bridge_presentations
                BEGIN SELECT RAISE(ABORT, 'append-only'); END;
            CREATE TRIGGER IF NOT EXISTS bridge_presentations_no_delete BEFORE DELETE ON bridge_presentations
                BEGIN SELECT RAISE(ABORT, 'append-only'); END;
            CREATE TRIGGER IF NOT EXISTS bridge_presentations_no_replace BEFORE INSERT ON bridge_presentations
                WHEN EXISTS (SELECT 1 FROM bridge_presentations WHERE knot = NEW.knot)
                BEGIN SELECT RAISE(IGNORE); END;
        """)
        db.execute('INSERT INTO bridge_presentations VALUES (?, ?, ?, ?, ?, ?)',
                   (name,*(json.dumps(item,separators=(',',':')) for item in presentation[:3]),
                    *map(int,presentation[3:])))
        return _decode(db.execute('SELECT word, bottom, top, bridges, writhe FROM bridge_presentations WHERE knot=?',
                                  (name,)).fetchone())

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
    if use_cache and link is None:
        stored = _lookup(CACHE,name) or _lookup(BUILTIN,name)
        if stored is not None:
            return stored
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
    if use_cache and link is None:
        return _remember(name,best)
    return best

if __name__ == '__main__':
    for name in sys.argv[1:]:
        r = bridge_presentation(name)
        print("%-5s %s" % (name, 'no bridge position found' if r is None else
              "b=%d writhe %+d word %s bottom %s top %s" % (r[3], r[4], r[0], r[1], r[2])))
