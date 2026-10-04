"""Untrusted exact source identities for the small-orbit leading-residue route.

Clear denominators independently in each polynomial.  The two resulting
integer polynomial products certify the quotient and its residue; they do
not certify matrix transport, DivsOK, minimality, or annihilation.
"""
import argparse
import hashlib
import json
import sys
from pathlib import Path

from sage.all import QQ, ZZ, lcm
from mincert import Qx, X, point_poly

sys.set_int_max_str_digits(0)


def integral(poly):
    den = ZZ(lcm([c.denominator() for c in poly.list()] or [1]))
    return int(den), [int(c * den) for c in poly.list()]


def produce(bank, output):
    hints = Path(f'out/mincert/8_11_{bank}_two_step_div_hints.json')
    system = Path('out/mincert/8_11_g2_system.json')
    rows = [Qx([QQ(c) for c in row])
            for row in json.loads(hints.read_text())['actual_source_rows']]
    rec = json.loads(system.read_text())['orders']['1' if bank == 'A' else '2']
    records = []
    for idx, orbit in enumerate(rec['local_data']['orbits'][:3]):
        lo, hi = map(int, orbit['window'])
        cap = sum(int(pn) for _, _, pn in orbit['points_j_ordp0_ordpn'])
        pi = point_poly(Qx([QQ(c) for c in orbit['canonical']]), lo, 2)
        if pi.degree() > 2:
            raise ValueError('bounded small-orbit producer only')
        dp, pz = integral(pi)
        for step in range(hi - lo + 1):
            for column, row in enumerate(rows):
                f = row(2**step * X)
                a, v = f, 0
                while v < cap and a % pi == 0:
                    a, v = a // pi, v + 1
                lead = a % pi
                r = (a - lead) // pi
                assert f == pi**v * a and a - lead == pi * r
                df, fz = integral(f)
                da, az = integral(a)
                dl, lz = integral(lead)
                dr, rz = integral(r)
                F, P, A, L, R = [Qx([QQ(c) for c in z]) for z in (fz, pz, az, lz, rz)]
                assert dp**v * da * F == df * P**v * A
                assert dp * dr * (dl * A - da * L) == da * dl * P * R
                records.append(dict(orbit_index=idx, window=[lo, hi], step=step,
                                    source_column=column, bound=v, cap=cap,
                                    pi_denominator=dp, pi_integer=pz,
                                    source_denominator=df, source_integer=fz,
                                    quotient_denominator=da, quotient_integer=az,
                                    residue_denominator=dl, residue_integer=lz,
                                    remainder_denominator=dr, remainder_integer=rz))
    if output.exists():
        raise FileExistsError('preserve previous producer artifact')
    result = dict(format='small-orbit-leading-source-integral-identities/1', bank=bank,
                  kernel_checked=False, whole_divisibility=False,
                  input_pins=[dict(path=str(p.resolve()), sha256=hashlib.sha256(p.read_bytes()).hexdigest())
                              for p in (hints, system)], records=records)
    output.write_text(json.dumps(result, indent=2) + '\n')
    return dict(records=len(records), kernel_checked=False,
                output_sha256=hashlib.sha256(output.read_bytes()).hexdigest())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bank', choices=['A', 'R'], required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(produce(args.bank, args.output)), flush=True)
