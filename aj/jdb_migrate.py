"""One-time migration of the JSON / npz data into the HDF5 store:  sage -python aj/jdb_migrate.py
  out/<knot>_cjones.json, out/ladder/<knot>_cjones.json  -> honest values (+ word/route metadata)
  out/qholo/<knot>_p<p>_engine.npz                        -> engine values at points
  out/qholo/<knot>_recC.json, <knot>_ahat.json            -> ops C, A (with certificates)
  out/<knot>_stored.json                                  -> ops A_cache (the Jones Recurrence cache operators)
Nothing is deleted; rerunning is idempotent."""
import sys, os, glob, json, re
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'skein'))
from jdb import JDB
from import_cache import parse
db = JDB()
honest_files = {}
for path in glob.glob('out/*_cjones.json') + glob.glob('out/ladder/*_cjones.json'):
    knot = os.path.basename(path).replace('_cjones.json', '')
    d = json.load(open(path)); NJ = max(int(k) for k in d['values'])
    if knot not in honest_files or NJ > honest_files[knot][0]: honest_files[knot] = (NJ, path, d)
for knot, (NJ, path, d) in sorted(honest_files.items()):
    have = len(db.honest(knot))
    if have >= NJ: print("%s: honest N<=%d already in the store" % (knot, have)); continue
    word = d.get('word'); word = [int(x) for x in (word.split() if isinstance(word, str) else word)] if word else None
    db.set_knot_meta(knot, crossings=int(knot.split('_')[0]), route=(d.get('route') or ('plat' if word is None else 'markov')), word=word, strands=d.get('strands'), source=path)
    for N in range(1, NJ + 1):
        v = d['values'].get(str(N))
        if v is None: break
        db.put_honest(knot, N, parse(v['J_normalised_q']), source=v.get('source', 'skein engine'), seconds=v.get('seconds'))
    print("%s: honest N<=%d from %s" % (knot, NJ, path))
for path in sorted(glob.glob('out/qholo/*_engine.npz')):
    m = re.match(r'(.+)_p(\d+)_engine\.npz', os.path.basename(path)); knot, p = m.group(1), int(m.group(2))
    z = np.load(path); a, J = z['a'], z['J']; a0, J0 = db.points(knot, p)
    if a0 is not None and J0.shape[0] >= J.shape[0] and set(a0.tolist()) >= set(a.tolist()): print("%s p=%d: points already in the store" % (knot, p)); continue
    db.put_points(knot, p, a, J, seed=1, backend='numpy', source=path); print("%s p=%d: %d points x %d colours" % (knot, p, a.shape[0], J.shape[0]))
for path in sorted(glob.glob('out/qholo/*_recC.json') + glob.glob('out/qholo/*_ahat.json')):
    d = json.load(open(path)); knot = d['knot']; kind = d['kind']
    u = {(b, j, e): c for b, j, e, c in (d['cells'] if kind == 'C' else d['coefficients'])}
    db.put_op(knot, kind, u, valid=bool(d.get('valid')), n_values=d.get('n_values'), info=d.get('info'), source=path); print("%s: op %s (%d terms, valid %s)" % (knot, kind, len(u), d.get('valid')))
for path in sorted(glob.glob('out/*_stored.json')):
    d = json.load(open(path)); knot = d['knot']; u = {(b, j, e): c for b, j, e, c in d['coefficients']}
    db.put_op(knot, 'A_cache', u, valid=True, source='Jones Recurrence cache'); print("%s: op A_cache (%d terms)" % (knot, len(u)))
db.log(event='migrate', files=len(honest_files))
print('--- store:'); os.system('sage -python aj/jdb.py 2>&1 | grep -v Warn')
