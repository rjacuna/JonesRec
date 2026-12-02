"""Append-only record of the operators (SQLite, standard library, no server and no licence).

The failure mode this fixes: an extraction that returned a worse operator than one already found silently replaced it.
Here nothing is ever updated or deleted -- the triggers below make UPDATE and DELETE raise, so the guarantee lives in
the storage layer rather than in the calling code -- and every extraction is a new immutable revision.  Which revision
is the current answer is a read-time decision: `best` prefers a window-validated one, then the smallest order (the
mathematical goal for an annihilator), then the fewest monomials, then the most recent.  A later, worse revision is
therefore recorded in full but cannot hide a better earlier one.

The legacy ``valid`` flag is producer validation, typically finite-window
agreement. It does not certify all-index annihilation or minimum order.

    from opstore import OpStore
    st = OpStore(); st.put('6_3', 'A', u, valid=True, info={...}, source='qholo ahat')
    u, meta = st.best('6_3', 'A'); st.revisions('6_3', 'A')

    python3 aj/opstore.py [revisions [KNOT [KIND]] | show KNOT [A|C] [unicode|ascii|latex]]
    python3 aj/opstore.py export KNOT [A|C] [--database PATH]
    (show: the best operator in Garoufalidis' E, Q notation, aj/pretty.py)
"""
import os, json, sqlite3, time

DEFAULT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'out', 'jonesrec_ops.sqlite')

SCHEMA = """
CREATE TABLE IF NOT EXISTS ops (
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  knot TEXT NOT NULL, kind TEXT NOT NULL,
  ord INTEGER NOT NULL, deg INTEGER NOT NULL, terms INTEGER NOT NULL, valid INTEGER NOT NULL,
  coeffs TEXT NOT NULL, info TEXT, source TEXT, created REAL NOT NULL);
CREATE INDEX IF NOT EXISTS ops_knot_kind ON ops(knot, kind);
CREATE TRIGGER IF NOT EXISTS ops_append_only_update BEFORE UPDATE ON ops
  BEGIN SELECT RAISE(ABORT, 'the operator record is append-only'); END;
CREATE TRIGGER IF NOT EXISTS ops_append_only_delete BEFORE DELETE ON ops
  BEGIN SELECT RAISE(ABORT, 'the operator record is append-only'); END;
CREATE TABLE IF NOT EXISTS events (
  id INTEGER PRIMARY KEY AUTOINCREMENT, kind TEXT NOT NULL, payload TEXT, created REAL NOT NULL);
CREATE TRIGGER IF NOT EXISTS events_append_only_update BEFORE UPDATE ON events
  BEGIN SELECT RAISE(ABORT, 'the event log is append-only'); END;
CREATE TRIGGER IF NOT EXISTS events_append_only_delete BEFORE DELETE ON events
  BEGIN SELECT RAISE(ABORT, 'the event log is append-only'); END;
"""


class OpStore:
    def __init__(self, path=None):
        self.path = path or DEFAULT
        os.makedirs(os.path.dirname(self.path), exist_ok=True)
        with self._con() as con: con.executescript(SCHEMA)

    def _con(self):
        con = sqlite3.connect(self.path, timeout=120); con.row_factory = sqlite3.Row
        con.execute("PRAGMA journal_mode=WAL"); return con

    def put(self, knot, kind, u, valid, info=None, source=None):
        """Record one extraction. u: {(b, j, e): int}. Returns the revision id."""
        keys = sorted(u)
        row = (knot, kind, max(b for b, _, _ in keys) if keys else 0, max(j for _, j, _ in keys) if keys else 0,
               len(keys), 1 if valid else 0, json.dumps([[b, j, e, int(u[(b, j, e)])] for (b, j, e) in keys]),
               json.dumps(info or {}, default=str), source or '', time.time())
        with self._con() as con:
            return con.execute("INSERT INTO ops (knot, kind, ord, deg, terms, valid, coeffs, info, source, created)"
                               " VALUES (?,?,?,?,?,?,?,?,?,?)", row).lastrowid

    def best(self, knot, kind):
        """Prefer producer validation, then lowest stored order, fewest monomials, most recent."""
        with self._con() as con:
            r = con.execute("SELECT * FROM ops WHERE knot=? AND kind=? ORDER BY valid DESC, ord ASC, terms ASC, id DESC"
                            " LIMIT 1", (knot, kind)).fetchone()
        if r is None: return None, None
        u = {(b, j, e): int(c) for b, j, e, c in json.loads(r['coeffs'])}
        return u, {k: r[k] for k in ('id', 'ord', 'deg', 'terms', 'valid', 'source', 'created')} | {'info': json.loads(r['info'] or '{}')}

    def revisions(self, knot=None, kind=None):
        sql = "SELECT id, knot, kind, ord, deg, terms, valid, source, created FROM ops"
        cond = [c for c in (('knot=?' if knot else None), ('kind=?' if kind else None)) if c]
        args = [x for x in (knot, kind) if x]
        if cond: sql += " WHERE " + " AND ".join(cond)
        with self._con() as con: return [dict(r) for r in con.execute(sql + " ORDER BY id", args)]

    def log(self, kind, **payload):
        with self._con() as con:
            con.execute("INSERT INTO events (kind, payload, created) VALUES (?,?,?)", (kind, json.dumps(payload, default=str), time.time()))

    def summary(self):
        with self._con() as con:
            return [dict(r) for r in con.execute(
                "SELECT knot, kind, COUNT(*) n, MIN(ord) best_ord, MIN(terms) fewest, SUM(valid) certified"
                " FROM ops GROUP BY knot, kind ORDER BY knot, kind")]


if __name__ == '__main__':
    import sys
    if sys.argv[1:2] == ['export']:
        import argparse
        parser = argparse.ArgumentParser(description='Export the best stored operator as exact sparse JSON.')
        parser.add_argument('knot')
        parser.add_argument('kind', nargs='?', choices=('A', 'C'), default='A')
        parser.add_argument('--database', default=DEFAULT, type=os.path.abspath)
        args = parser.parse_args(sys.argv[2:])
        if not os.path.isfile(args.database):
            parser.error(f'Operator database does not exist: {args.database}')
        operator, metadata = OpStore(args.database).best(args.knot, args.kind)
        if operator is None:
            parser.error(f'No {args.kind} operator stored for {args.knot}')
        print(json.dumps({'knot': args.knot, 'kind': args.kind, 'revision': metadata['id'],
                          'coefficients': [[*key, value] for key, value in sorted(operator.items())]}))
        sys.exit(0)
    st = OpStore()
    if len(sys.argv) > 2 and sys.argv[1] == 'show':               # show KNOT [A|C] [unicode|ascii|latex]
        from pretty import pretty, action_legend
        for kind in ([sys.argv[3]] if len(sys.argv) > 3 else ['A', 'C']):
            u, meta = st.best(sys.argv[2], kind)
            if u is None: print("%s %s: nothing stored" % (sys.argv[2], kind)); continue
            print("# revision %d, valid %d, %s" % (meta['id'], meta['valid'], meta['source']))
            print(action_legend(kind, style=sys.argv[4] if len(sys.argv) > 4 else 'EQ'))
            print(pretty(u, kind, sys.argv[4] if len(sys.argv) > 4 else 'EQ', sys.argv[2], max_core=200)); print()
    elif len(sys.argv) > 1 and sys.argv[1] == 'revisions':
        for r in st.revisions(*sys.argv[2:]):
            print("%5d %-5s %-2s order %-3d degree %-3d %7d terms  valid %d  %s" % (
                r['id'], r['knot'], r['kind'], r['ord'], r['deg'], r['terms'], r['valid'], r['source']))
    else:
        for r in st.summary():
            print("%-5s %-2s %d revision(s), best stored order %d, fewest %d terms, %d producer-validated" % (
                r['knot'], r['kind'], r['n'], r['best_ord'], r['fewest'], r['certified'] or 0))
