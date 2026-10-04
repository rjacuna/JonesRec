"""Untrusted companion-window test using only minimal-valuation coefficients.

The tropical bound need not be sharp.  The accompanying coefficient is the
coefficient at that bound even when it vanishes; we deliberately do not raise
the bound after a cancellation, since doing so would require another jet.
This is a prospective certificate producer, never a Lean divisibility proof.
"""
import argparse
import hashlib
import json
import sys
from pathlib import Path

from sage.all import QQ
from mincert import Qx, X, point_poly

sys.set_int_max_str_digits(0)


def produce(bank, output):
    hints = Path(f'out/mincert/8_11_{bank}_two_step_div_hints.json')
    system = Path('out/mincert/8_11_g2_system.json')
    polys = [Qx([QQ(c) for c in row])
             for row in json.loads(hints.read_text())['actual_source_rows']]
    n = len(polys) - 1
    rec = json.loads(system.read_text())['orders']['1' if bank == 'A' else '2']
    jobs = []
    for idx, orbit in enumerate(rec['local_data']['orbits'][:3]):
        lo, hi = map(int, orbit['window'])
        s = sum(int(pn) for _, _, pn in orbit['points_j_ordp0_ordpn'])
        pi = point_poly(Qx([QQ(c) for c in orbit['canonical']]), lo, 2)
        if pi.degree() > 2:
            raise ValueError('this diagnostic is bounded to linear/quadratic orbits')
        bounds = [[0 if i == j else s for j in range(n)] for i in range(n)]
        leading = [[Qx(i == j) for j in range(n)] for i in range(n)]
        encode = lambda c: [str(z) for z in c.list()]
        sources, stages = [], []
        for step in range(hi - lo + 1):
            vals, coeffs = [], []
            for poly in polys:
                c = poly(2**step * X)
                v = 0
                while v < s and c % pi == 0:
                    c = c // pi
                    v += 1
                vals.append(v)
                coeffs.append(Qx(0) if v == s else c % pi)
            nb, nl = [], []
            for row, lead in zip(bounds, leading):
                rb, rl = [], []
                for col in range(n - 1):
                    b = min(s, row[col + 1] + vals[n])
                    rb.append(b)
                    rl.append(Qx(0) if b == s else (lead[col + 1] * coeffs[n]) % pi)
                costs = [row[k] + vals[k] for k in range(n)]
                b = min(s, min(costs))
                rb.append(b)
                rl.append(Qx(0) if b == s else
                          (-sum(lead[k] * coeffs[k] for k in range(n) if costs[k] == b)) % pi)
                nb.append(rb)
                nl.append(rl)
            bounds, leading = nb, nl
            sources.append(dict(valuations=vals, leading=[encode(c) for c in coeffs]))
            stages.append(dict(bounds=bounds, leading=[[encode(c) for c in r] for r in leading]))
        deficient = [(i, j, bounds[i][j], encode(leading[i][j]))
                     for i in range(n) for j in range(n) if bounds[i][j] < s]
        sufficient = all(v == s - 1 and not c for _, _, v, c in deficient)
        jobs.append(dict(orbit_index=idx, window=[lo, hi], power=s,
                         canonical=orbit['canonical'], source_steps=sources,
                         stages=stages, deficient_terminal=deficient,
                         leading_cancellation_suffices=sufficient))
    if output.exists():
        raise FileExistsError('preserve previous diagnostic')
    result = dict(format='actual-companion-minimal-valuation-coefficient/1', bank=bank,
                  kernel_checked=False, whole_divisibility=False,
                  input_pins=[dict(path=str(p.resolve()), sha256=hashlib.sha256(p.read_bytes()).hexdigest())
                              for p in (hints, system)], orbits=jobs)
    output.write_text(json.dumps(result, indent=2) + '\n')
    return [dict(orbit_index=j['orbit_index'], sufficient=j['leading_cancellation_suffices'],
                 deficient_count=len(j['deficient_terminal']),
                 nonzero_leading_count=sum(bool(c) for _, _, _, c in j['deficient_terminal']))
            for j in jobs]


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bank', choices=['A', 'R'], required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(produce(args.bank, args.output)), flush=True)
