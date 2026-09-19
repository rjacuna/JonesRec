"""Import the coloured Jones values of the apoly Jones Recurrence cache into JonesRec's JSON layout.
    sage -python skein/import_cache.py [--db PATH] [--knots 6_2,7_2] [--ladder]
Genuine values (table `jones`) go to out/<knot>_cjones.json, merged with an existing file (every overlapping N must agree,
up to the textual normalisation); recurrence-extended values (table `jones_ext`) go to out/<knot>_cjones_ext.json
(genuine + extended, each value tagged with its source) and are never mixed into the main file. With --ladder the main
file is also placed at out/ladder/<knot>_cjones.json when none exists there."""
import sys, os, json, sqlite3, re
args = sys.argv[1:]
def opt(name, default): return args[args.index(name) + 1] if name in args else default
DB = opt('--db', '/Users/drakezhard/Projects/apoly/Jones Recurrence/jones_cache.db'); ONLY = opt('--knots', None)

# `parse` below is imported by the solver, which has no use for the cache this script migrates from -- and that cache
# is a file on one particular machine.  Opening it at import time made importing the parser fail anywhere else, which
# is how a run on a fresh instance died before it started.  The connection is made when the migration actually runs.
con = None
def _con():
    global con
    if con is None: con = sqlite3.connect(DB)
    return con
def parse(s):
    """'q^-4 - q^-3 + 3*q^-1 - 1 + 2*q' or JonesRec's '1*q^-12 + -1*q^-11 + 4' -> {exponent: coefficient};
    anything else (e.g. the cache's '(q^840 - ...)/q^420') through Sage's Laurent polynomial ring"""
    m = re.match(r'^\((.*)\)\s*/\s*q(?:\^(\d+))?$', s.strip())     # the cache's '(poly)/q^k' form
    if m: return {e - int(m.group(2) or 1): c for e, c in parse(m.group(1)).items()}
    d = {}
    for term in re.sub(r'(?<!\^)\s*-\s*', ' + -', s.strip()).split(' + '):
        term = term.strip().replace(' ', '').lstrip('+')
        if not term: continue
        m = re.match(r'^([+-]?\d*)\*?(q(?:\^([+-]?\d+))?)?$', term)
        c, qpart, e = m.group(1), m.group(2), m.group(3)
        c = int(c) if c not in ('', '+', '-') else (1 if c != '-' else -1)
        e = 0 if not qpart else (1 if e is None else int(e))
        d[e] = d.get(e, 0) + c
    return {e: c for e, c in d.items() if c}
def fmt(d): return ' + '.join(('%d*q^%d' % (c, e)) if e else '%d' % c for e, c in sorted(d.items()))
# Imported for parse/fmt only when not run as a script.  (This used to read `sys.exit` with no call, which did
# nothing; the migration below is guarded by __name__ and the cache connection is lazy.)
knots = [k for (k,) in _con().execute("select distinct knot from jones order by knot")] if __name__ == '__main__' else []
if ONLY: knots = [k for k in knots if k in ONLY.split(',')]
if __name__ == '__main__': os.makedirs('out', exist_ok=True)   # the migration's output dir; importing parse must not touch the filesystem
for knot in knots:
    genuine = {int(N): parse(v) for N, v in _con().execute("select N, value from jones where knot=?", (knot,))}
    ext = {int(N): parse(v) for N, v in _con().execute("select N, value from jones_ext where knot=?", (knot,))}
    path = 'out/%s_cjones.json' % knot
    data = json.load(open(path)) if os.path.exists(path) else {'word': None, 'strands': None, 'route': 'apoly jones_cache', 'values': {}}
    vals = data['values']; checked = 0; bad = []
    for N, d in genuine.items():
        if str(N) in vals:
            mine = parse(vals[str(N)]['J_normalised_q']); checked += 1
            if mine != d: bad.append(N)
        else: vals[str(N)] = {'J_normalised_q': fmt(d), 'terms': str(len(d)), 'source': 'apoly jones_cache'}
    data['values'] = dict(sorted(vals.items(), key=lambda kv: int(kv[0])))
    json.dump(data, open(path, 'w'))
    NJ = max(int(k) for k in vals)
    msg = "%s: cache N<=%d; file now N<=%d (%d overlapping values checked%s)" % (knot, max(genuine), NJ, checked, ', ALL AGREE' if checked and not bad else (', MISMATCH at N=%s' % bad if bad else ''))
    if ext:
        allv = {**{str(N): dict(v, source=v.get('source', 'skein')) for N, v in vals.items()}, **{str(N): {'J_normalised_q': fmt(d), 'terms': str(len(d)), 'source': 'apoly jones_ext (recurrence-extended)'} for N, d in ext.items() if str(N) not in vals}}
        json.dump(dict(data, values=dict(sorted(allv.items(), key=lambda kv: int(kv[0])))), open('out/%s_cjones_ext.json' % knot, 'w'))
        msg += "; extended values N<=%d -> out/%s_cjones_ext.json" % (max(ext), knot)
    if '--ladder' in args:
        lp = 'out/ladder/%s_cjones.json' % knot
        if not os.path.exists(lp): json.dump(data, open(lp, 'w')); msg += "; -> %s" % lp
    print(msg)
