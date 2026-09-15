#!/usr/bin/env sage
"""Run Brown–Jordan's setup (no elimination) and export the G-algebra data as JSON.
    sage bj_export.sage 5_2 [--pachner '[{"tet":0,"face":2}]']"""
import sys, os, json, logging
sys.path.insert(0, 'vendor/quantum-A-polynomial')
os.chdir('vendor/quantum-A-polynomial')       # their code reads data/ relative paths
logging.basicConfig(level=logging.WARNING)
logger = logging.getLogger(__name__)
sage.repl.load.load('main.sage', globals())
knot = sys.argv[1]
moves = json.loads(sys.argv[3]) if len(sys.argv) > 3 and sys.argv[2] == '--pachner' else []
t = QuantumAPolynomial(knot, moves, finish_variable_elimination=False)
t.compute_skein_module()
H = t.H
names = [str(g) for g in H.gens()]
idx = {n: i for i, n in enumerate(names)}
F = H.free_algebra()
# q-commutation: their relations dict maps g1*g2 -> qrt2^k * g2*g1 (g1 later than g2)
rels = []
for key, val in H.relations().items():
    ks = str(key).split('*'); g1, g2 = ks[0], ks[1]          # key = g1*g2, value = coeff * g2*g1
    rels.append({"g1": g1, "g2": g2, "coeff": str(val.lc())})
def terms(elem):
    out = []
    gens = [str(g) for g in elem.parent().gens()]
    try:
        items = list(elem.dict().items())            # {ETuple: coeff}
        for e, c in items:
            exps = {gens[i]: int(e[i]) for i in range(len(gens)) if e[i] != 0}
            out.append({"coeff": str(c), "mono": exps})
        return out
    except Exception:
        pass
    for m in elem.monomials():
        c = elem.monomial_coefficient(m)
        ms = str(m); exps = {}
        if ms != '1':
            for f in ms.split('*'):
                if '^' in f:
                    v, e = f.split('^'); exps[v] = int(e)
                else:
                    exps[f] = exps.get(f, 0) + 1
        out.append({"coeff": str(c), "mono": exps})
    return out
data = {
    "knot": knot, "num_tet": int(t.num_tet), "gens": names, "relations": rels,
    "inverse_relations": [terms(e) for e in t.inverse_relations],
    "bulk": [terms(e) for e in t.bulk_relations_in_alg],
    "threads": [terms(e) for e in t.thread_monomials_in_g_alg],   # each = c * monomial; relation: element = 1
    "skeletal": [str(g) for g in t.skeletal_gens],
    "ref_A": t.ref_A_poly.strip(),
}
os.chdir('../..')
with open('out/%s.json' % knot, 'w') as f:
    json.dump(data, f, indent=1)
print("exported out/%s.json: %d generators, %d bulk relations, %d thread relations, skeletal %s" % (knot, len(names), len(data['bulk']), len(data['threads']), data['skeletal']))
