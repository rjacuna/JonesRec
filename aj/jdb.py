"""The JonesRec store: one SQLite database (out/jonesrec.sqlite) that any number of processes may read and write at any
time.

The engine values are the bulk of it, and they are kept as IMMUTABLE BLOCKS: one row per (knot, prime, evaluation point,
colour range) holding that point's J(N) over those colours.  Three things follow, and all three were problems with the
single HDF5 file this replaces.  Concurrency: a writer inserts the block it has just computed and commits in
milliseconds, so processes working on different knots -- or on different colours of the same knot -- never wait on each
other, where an HDF5 writer held the whole store and starved every other process.  Idempotence: a block already present
is ignored rather than rewritten, so two processes computing the same colours waste time but cannot corrupt anything.
Growth: extending a point to more colours appends a block and leaves the earlier ones untouched, which is what makes
growing the colour count cheap.

Nothing is ever updated or deleted; triggers enforce that, as in aj/opstore.py, which holds the operators.

    from jdb import JDB; db = JDB()
    db.put_honest('6_2', 3, {e: c}); J = db.honest('6_2')
    a, Jm = db.points('8_5', p)          # (points,), (colours, points) int64, -1 where not computed yet
    db.put_points('8_5', p, a, Jm)       # stores only the blocks that are new
"""
import os, json, time, sqlite3
import numpy as np

DEFAULT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'out', 'jonesrec.sqlite')

SCHEMA = """
CREATE TABLE IF NOT EXISTS knot_meta (
  id INTEGER PRIMARY KEY AUTOINCREMENT, knot TEXT NOT NULL, meta TEXT NOT NULL, created REAL NOT NULL);
CREATE INDEX IF NOT EXISTS knot_meta_knot ON knot_meta(knot);
CREATE TABLE IF NOT EXISTS honest (
  knot TEXT NOT NULL, n INTEGER NOT NULL, value TEXT NOT NULL, terms INTEGER, source TEXT, created REAL NOT NULL,
  PRIMARY KEY (knot, n));
CREATE TABLE IF NOT EXISTS jblocks (
  knot TEXT NOT NULL, prime INTEGER NOT NULL, apt INTEGER NOT NULL, nlo INTEGER NOT NULL, nhi INTEGER NOT NULL,
  data BLOB NOT NULL, backend TEXT, created REAL NOT NULL, PRIMARY KEY (knot, prime, apt, nlo));
CREATE INDEX IF NOT EXISTS jblocks_knot ON jblocks(knot, prime);
CREATE TABLE IF NOT EXISTS events (
  id INTEGER PRIMARY KEY AUTOINCREMENT, kind TEXT NOT NULL, payload TEXT, created REAL NOT NULL);
CREATE TRIGGER IF NOT EXISTS honest_ao_u BEFORE UPDATE ON honest BEGIN SELECT RAISE(ABORT, 'append-only'); END;
CREATE TRIGGER IF NOT EXISTS honest_ao_d BEFORE DELETE ON honest BEGIN SELECT RAISE(ABORT, 'append-only'); END;
CREATE TRIGGER IF NOT EXISTS jblocks_ao_u BEFORE UPDATE ON jblocks BEGIN SELECT RAISE(ABORT, 'append-only'); END;
CREATE TRIGGER IF NOT EXISTS jblocks_ao_d BEFORE DELETE ON jblocks BEGIN SELECT RAISE(ABORT, 'append-only'); END;
CREATE TRIGGER IF NOT EXISTS meta_ao_u BEFORE UPDATE ON knot_meta BEGIN SELECT RAISE(ABORT, 'append-only'); END;
CREATE TRIGGER IF NOT EXISTS meta_ao_d BEFORE DELETE ON knot_meta BEGIN SELECT RAISE(ABORT, 'append-only'); END;
"""
# The solver's kernel store lives here too: every point a rec_C or Ahat extraction solves, keyed by its content, so an
# interrupted reconstruction resumes instead of re-solving.  The DDL is the solver's own (qhsolve.KERNEL_SCHEMA).
from qhsolve import KERNEL_SCHEMA, SQLiteKernelStore
SCHEMA += KERNEL_SCHEMA


def fmt_poly(d): return ' + '.join(('%d*q^%d' % (c, e)) if e else '%d' % c for e, c in sorted(d.items()))

def parse_poly(s):
    out = {}
    for term in s.split(' + '):
        term = term.strip()
        if not term: continue
        if '*q^' in term: c, e = term.split('*q^'); out[int(e)] = int(c)
        else: out[0] = int(term)
    return out


class JDB:
    def __init__(self, path=None):
        self.path = path or DEFAULT
        os.makedirs(os.path.dirname(self.path), exist_ok=True)
        with self._con() as con: con.executescript(SCHEMA)

    def kernel_store(self):
        """The permanent kernel store for the solver: the `kernels` table of this database."""
        return SQLiteKernelStore(self.path)

    def _con(self):
        con = sqlite3.connect(self.path, timeout=300); con.row_factory = sqlite3.Row
        con.execute("PRAGMA journal_mode=WAL")       # readers and the writer proceed together
        con.execute("PRAGMA busy_timeout=300000")
        con.execute("PRAGMA synchronous=NORMAL")
        return con

    # ---- knots
    def knots(self):
        with self._con() as con: return [r[0] for r in con.execute("SELECT DISTINCT knot FROM knot_meta ORDER BY knot")]
    def knot_meta(self, knot):
        with self._con() as con:
            r = con.execute("SELECT meta FROM knot_meta WHERE knot=? ORDER BY id DESC LIMIT 1", (knot,)).fetchone()
        return json.loads(r[0]) if r else None
    def set_knot_meta(self, knot, **attrs):
        meta = self.knot_meta(knot) or {}
        for k, v in attrs.items():
            if v is None: continue
            meta[k] = list(np.asarray(v).tolist()) if isinstance(v, (list, tuple, np.ndarray)) else (
                int(v) if isinstance(v, np.integer) else v)
        with self._con() as con:
            con.execute("INSERT INTO knot_meta (knot, meta, created) VALUES (?,?,?)", (knot, json.dumps(meta, default=str), time.time()))

    # ---- honest values
    def honest(self, knot):
        with self._con() as con:
            rows = {r['n']: r['value'] for r in con.execute("SELECT n, value FROM honest WHERE knot=?", (knot,))}
        out = []
        for n in range(1, (max(rows) if rows else 0) + 1):
            if n not in rows: break
            out.append(parse_poly(rows[n]))
        return out
    def put_honest(self, knot, n, poly, **attrs):
        with self._con() as con:
            con.execute("INSERT OR IGNORE INTO honest (knot, n, value, terms, source, created) VALUES (?,?,?,?,?,?)",
                        (knot, int(n), fmt_poly(poly), len(poly), str(attrs.get('source', '')), time.time()))

    # ---- engine values at points, as immutable (point, colour range) blocks
    def points(self, knot, p, apts=None):
        """(points (K,), values (colours, K) int64 with -1 where a point has not been computed that far)."""
        with self._con() as con:
            rows = list(con.execute("SELECT apt, nlo, nhi, data FROM jblocks WHERE knot=? AND prime=? ORDER BY apt, nlo",
                                    (knot, int(p))))
        if not rows: return None, None
        per = {}
        for r in rows: per.setdefault(r['apt'], []).append((r['nlo'], r['nhi'], r['data']))
        keep = sorted(per) if apts is None else [int(a) for a in apts if int(a) in per]
        if not keep: return None, None
        nmax = max(max(b[1] for b in per[a]) for a in keep)
        J = np.full((nmax, len(keep)), -1, dtype=np.int64)
        for i, a in enumerate(keep):
            for nlo, nhi, blob in per[a]: J[nlo:nhi, i] = np.frombuffer(blob, dtype=np.int64)
        return np.array(keep, dtype=np.int64), J

    def put_points(self, knot, p, a, J, **attrs):
        """Store whatever of J is new: per point, the contiguous colours beyond what that point already holds."""
        a = np.asarray(a, dtype=np.int64); J = np.asarray(J, dtype=np.int64); n = 0
        with self._con() as con:
            # One transaction: read what each point holds and insert the extension inside it.  Reading `have` outside
            # would let two writers both see the same top, and the second block -- possibly the longer one -- would be
            # dropped by INSERT OR IGNORE on the (apt, nlo) key, silently losing the colours it alone had.
            con.execute("BEGIN IMMEDIATE")
            # The CONTIGUOUS top, not MAX(nhi).  `points` fills gaps with the -1 sentinel and readers stop at the
            # first one, so a point holding [0,10) and [20,30) holds ten colours, not thirty.  Taking MAX here meant
            # that after one lost checkpoint the parent's own write was computed against 30, so it either wrote
            # nothing or wrote another block above the gap -- stranding the colours it had just computed, while
            # points_status went on reporting the higher figure.
            chain = {}
            for r in con.execute("SELECT apt, nlo, nhi FROM jblocks WHERE knot=? AND prime=? ORDER BY apt, nlo",
                                 (knot, int(p))):
                t = chain.get(r['apt'], 0)
                if r['nlo'] <= t: chain[r['apt']] = max(t, r['nhi'])
            have = chain
            now = time.time(); rows = []
            for i, pt in enumerate(a):
                col = J[:, i]; valid = int(np.argmax(col < 0)) if bool((col < 0).any()) else int(col.shape[0])
                lo = int(have.get(int(pt), 0))
                if valid > lo:
                    rows.append((knot, int(p), int(pt), lo, valid, col[lo:valid].tobytes(), str(attrs.get('backend', '')), now))
            if rows:
                con.executemany("INSERT OR IGNORE INTO jblocks (knot, prime, apt, nlo, nhi, data, backend, created)"
                                " VALUES (?,?,?,?,?,?,?,?)", rows)
            n = len(rows)
        return n

    def put_blocks(self, knot, p, apts, nlo, arr, backend=''):
        """Store one colour range for many points at once: arr is (nhi - nlo, K) for the points apts.

        This is what lets a long engine run checkpoint inside a colour range instead of only when a whole batch of
        points is finished.  Blocks must stay contiguous per point -- `points` fills gaps with the -1 sentinel and
        `J_at_points` treats the first -1 as the end of what a point holds, so a block written above a gap would be
        ignored rather than trusted.  Insertion is idempotent on (knot, prime, apt, nlo), so a worker that is killed
        and re-run costs nothing."""
        arr = np.asarray(arr, dtype=np.int64); apts = np.asarray(apts, dtype=np.int64)
        if arr.ndim != 2 or arr.shape[1] != apts.shape[0]:      # too few columns raises later, too many truncates
            raise ValueError("put_blocks: values are %s but %d points were given" % (arr.shape, apts.shape[0]))
        nhi = int(nlo) + arr.shape[0]
        if nhi <= int(nlo): return 0
        now = time.time()
        rows = [(knot, int(p), int(pt), int(nlo), nhi, arr[:, i].tobytes(), backend, now) for i, pt in enumerate(apts)]
        with self._con() as con:
            con.executemany("INSERT OR IGNORE INTO jblocks (knot, prime, apt, nlo, nhi, data, backend, created)"
                            " VALUES (?,?,?,?,?,?,?,?)", rows)
        return len(rows)

    def points_status(self, knot, p):
        """(colours every point actually holds, number of points).  Contiguous top per point, for the reason in
        put_points: a block above a gap is not readable, so counting it would overstate what the store can serve."""
        chain = {}
        with self._con() as con:
            for r in con.execute("SELECT apt, nlo, nhi FROM jblocks WHERE knot=? AND prime=? ORDER BY apt, nlo",
                                 (knot, int(p))):
                t = chain.get(r['apt'], 0)
                if r['nlo'] <= t: chain[r['apt']] = max(t, r['nhi'])
        rows = list(chain.values())
        return (min(rows) if rows else 0, len(rows))

    # ---- operators live in the append-only record
    def op(self, knot, kind):
        from opstore import OpStore
        return OpStore().best(knot, kind)
    def put_op(self, knot, kind, u, **attrs):
        from opstore import OpStore
        OpStore().put(knot, kind, u, valid=bool(attrs.get('valid')), info={k: v for k, v in attrs.items() if k != 'valid'},
                      source=attrs.get('source') or 'qholo')

    # ---- provenance
    def log(self, **event):
        kind = event.pop('event', 'event')
        with self._con() as con:
            con.execute("INSERT INTO events (kind, payload, created) VALUES (?,?,?)", (kind, json.dumps(event, default=str), time.time()))

    def summary(self):
        out = []
        with self._con() as con:
            knots = [r[0] for r in con.execute("SELECT DISTINCT knot FROM knot_meta ORDER BY knot")]
            for knot in knots:
                # the contiguous top per point, as put_points and points_status count it, not MAX(nhi): a block above
                # a gap is not readable and must not be reported as depth
                primes = [r[0] for r in con.execute("SELECT DISTINCT prime FROM jblocks WHERE knot=?", (knot,))]
                pts = {}
                for p in primes:
                    chain = {}
                    for r in con.execute("SELECT apt, nlo, nhi FROM jblocks WHERE knot=? AND prime=? ORDER BY apt, nlo", (knot, int(p))):
                        t = chain.get(r['apt'], 0)
                        if r['nlo'] <= t: chain[r['apt']] = max(t, r['nhi'])
                    if chain: pts[p] = (min(chain.values()), len(chain))
                meta = self.knot_meta(knot) or {}
                out.append((knot, meta.get('route', '?'), len(self.honest(knot)), pts))
        return out


if __name__ == '__main__':
    import sys
    db = JDB(sys.argv[1] if len(sys.argv) > 1 else None)
    for knot, route, NJ, pts in db.summary():
        print("%-6s %-7s honest N<=%-3d points %s" % (knot, route, NJ, {p: '%dx%d' % (v[0], v[1]) for p, v in pts.items()}))
