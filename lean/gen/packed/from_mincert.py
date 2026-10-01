"""Extract a packed inverse pilot from an existing MINCERT system record.

Run with sage -python. This benchmarks inverse checking only: the exported
Lean theorem does NOT identify the supplied matrix with the orbit witness.
That remains a separate obligation in Sys/WitnessPacked.lean.
"""
from pathlib import Path
import argparse
import json
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'aj'))
from sage.all import QQ
from mincert import Qx, X, Kx, point_poly, orbit_matrix
from pilot import generate


def extract(data, order, class_index):
    rec = data['orders'][str(order)]
    if rec['route'] != 'system':
        raise ValueError('requires a system-route record')
    cls = rec['classes'][class_index]
    if cls['excluded_by'] != 'rank witness':
        raise ValueError('requires a nonsingular rank witness')
    g = data['g']
    rows = data['common']['cofactor']['R'] if rec.get('operator') == 'R' else data['common']['Ahat_g']
    P = [Qx(row) for row in rows]
    orbits = rec['local_data']['orbits']
    c = Kx(QQ(cls['phi0']) * QQ(g) ** (-cls['mu_tropical'])) * Kx(X) ** cls['gamma0']
    for ob, growth in zip(orbits, cls['growth']):
        pa = point_poly(Qx([QQ(x) for x in ob['canonical']]), ob['window'][0], g)
        c *= (Kx(pa) / pa[0]) ** growth
    D = Qx(1)
    for oi, j, exponent in cls['D_points_orbit_j_P']:
        D *= point_poly(Qx([QQ(x) for x in orbits[oi]['canonical']]), j, g) ** exponent
    w = cls['witness']
    M = orbit_matrix(P, g, rec['k'], c, D, cls['d'], w['p'], w['x0'])
    B = M.inverse()
    return dict(p=int(w['p']), A=[[int(x) for x in row] for row in M.rows()],
                B=[[int(x) for x in row] for row in B.rows()],
                source=dict(knot=data['knot'], order=order, class_index=class_index,
                            k=rec['k'], d=cls['d'], x0=w['x0'], g=g),
                scope='inverse only; orbit matrix identity not certified by this pilot')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('certificate', type=Path)
    ap.add_argument('--order', type=int, required=True)
    ap.add_argument('--class-index', type=int, default=0)
    ap.add_argument('--output', type=Path, required=True)
    ap.add_argument('--lean', type=Path)
    args = ap.parse_args()
    result = extract(json.loads(args.certificate.read_text()), args.order, args.class_index)
    args.output.write_text(json.dumps(result))
    if args.lean:
        args.lean.write_text(generate(result['A'], result['B'], result['p']))
    print(json.dumps(dict(source=result['source'], p=result['p'], size=len(result['A']), scope=result['scope'])))
