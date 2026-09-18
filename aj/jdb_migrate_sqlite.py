"""One-time migration of the HDF5 store into the SQLite one: sage -python aj/jdb_migrate_sqlite.py [old.h5]"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from jdb import JDB
import jdb_hdf5
old = jdb_hdf5.JDB(sys.argv[1] if len(sys.argv) > 1 else None); new = JDB()
for knot in old.knots():
    meta = old.knot_meta(knot) or {}
    new.set_knot_meta(knot, **{k: v for k, v in meta.items() if k not in ('created',)})
    J = old.honest(knot)
    for n, poly in enumerate(J, 1): new.put_honest(knot, n, poly, source=meta.get('source', 'migrated'))
    tot = 0
    with old._open('a') as f:
        primes = [int(k[1:]) for k in f['knots/%s/points' % knot]] if 'knots/%s/points' % knot in f else []
    for p in primes:
        a, Jm = old.points(knot, p)
        if a is None: continue
        tot += new.put_points(knot, p, a, Jm, backend='migrated')
    print("%-6s honest %d, point blocks %d" % (knot, len(J), tot), flush=True)
new.log(event='migrate', source='hdf5')
print('--- store now:')
for knot, route, NJ, pts in new.summary():
    print("%-6s %-7s honest N<=%-3d points %s" % (knot, route, NJ, {p: '%dx%d' % (v[0], v[1]) for p, v in pts.items()}))
