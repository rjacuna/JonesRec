"""Scan the thread specialisation r_i = t^k of an exported Brown-Jordan ideal, re-eliminate (exact torus_elim) and test the
elements in J-coordinates (aj/jcoords.py) and against BJ's (1.7) for 3_1.   sage -python thread_scan.py out/KNOT.json KNOT_cjones.json kmin kmax"""
import sys, json, subprocess, os, re
sys.path.insert(0, os.path.dirname(__file__))
from jcoords import parse_elements, jseq, test_elements
path, jpath, kmin, kmax = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
D = json.load(open(path)); seq = jseq(jpath)
tmp = '/tmp/thread_scan_tmp.json'
for k in range(kmin, kmax + 1):
    D2 = json.loads(json.dumps(D))
    for th in D2['threads']:
        for term in th:
            (g, e), = term['mono'].items()
            term['coeff'] = ('1/qrt2^%d' % k if k > 0 else 'qrt2^%d' % (-k)) if g.startswith('r') and not g.startswith('ri') else ('qrt2^%d' % k if k > 0 else '1/qrt2^%d' % (-k))
    json.dump(D2, open(tmp, 'w'))
    out = subprocess.run(['sage', 'torus_elim.sage', tmp], capture_output=True, text=True, timeout=600).stdout
    open('/tmp/thread_scan_elems.log', 'w').write(out)
    els = parse_elements('/tmp/thread_scan_elems.log')
    if not els: print("k=%d: no elements" % k); continue
    best = test_elements(els, seq)
    print("k=%3d: %d elements (terms %s); best J-coordinates hit: %s" % (k, len(els), [len(e) for e in els], best), flush=True)
