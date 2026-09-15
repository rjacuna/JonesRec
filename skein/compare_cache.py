"""Compare out/KNOT_cjones.json (modular skein engine) with the Jones Recurrence cache, exactly."""
import sys, json, sqlite3, re
knot, path = sys.argv[1], sys.argv[2]
con = sqlite3.connect('/Users/drakezhard/Projects/apoly/Jones Recurrence/jones_cache.db')
def parse(s):
    d = {}
    for m in re.finditer(r'([+-]?)\s*(\d+)?\s*\*?\s*(q)?(?:\^(-?\d+))?', s.replace(' ', '')):
        sign, coef, qq, ex = m.groups()
        if not (coef or qq): continue
        c = int(coef) if coef else 1
        if sign == '-': c = -c
        e = int(ex) if ex else (1 if qq else 0)
        d[e] = d.get(e, 0) + c
    return {e: c for e, c in d.items() if c}
vals = json.load(open(path))['values']
for N in sorted(int(k) for k in vals):
    ref = con.execute("select value, compute_seconds from jones where knot=? and N=?", (knot, N)).fetchone()
    ours = parse(vals[str(N)]['J_normalised_q'])
    if ref is None:
        print("N=%2d: %6.1f s, %d terms (no cached value)" % (N, vals[str(N)]['seconds'], len(ours))); continue
    same = parse(ref[0]) == ours
    print("N=%2d: %6.1f s (Levitt %8.1f s), %d terms: %s" % (N, vals[str(N)]['seconds'], ref[1], len(ours), "EQUAL to cache" if same else "DIFFERS"))
