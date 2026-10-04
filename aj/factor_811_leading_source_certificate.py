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


def produce(bank, output, selected_records=None):
    hints = Path(f'out/mincert/8_11_{bank}_two_step_div_hints.json')
    system = Path('out/mincert/8_11_g2_system.json')
    rows = [Qx([QQ(c) for c in row])
            for row in json.loads(hints.read_text())['actual_source_rows']]
    rec = json.loads(system.read_text())['orders']['1' if bank == 'A' else '2']
    records = []
    ordinal = 0
    selected = None if selected_records is None else set(selected_records)
    emitted_indices = []
    for idx, orbit in enumerate(rec['local_data']['orbits'][:3]):
        lo, hi = map(int, orbit['window'])
        cap = sum(int(pn) for _, _, pn in orbit['points_j_ordp0_ordpn'])
        pi = point_poly(Qx([QQ(c) for c in orbit['canonical']]), lo, 2)
        if pi.degree() > 2:
            raise ValueError('bounded small-orbit producer only')
        dp, pz = integral(pi)
        for step in range(hi - lo + 1):
            for column, row in enumerate(rows):
                current_index = ordinal
                ordinal += 1
                if selected is not None and current_index not in selected:
                    continue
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
                emitted_indices.append(current_index)
    if output.exists():
        raise FileExistsError('preserve previous producer artifact')
    result = dict(format='small-orbit-leading-source-integral-identities/1', bank=bank,
                  kernel_checked=False, whole_divisibility=False,
                  input_pins=[dict(path=str(p.resolve()), sha256=hashlib.sha256(p.read_bytes()).hexdigest())
                              for p in (hints, system)], records=records)
    if selected is not None:
        if selected != set(emitted_indices):
            raise ValueError('selected record index outside the actual source family')
        result['parent_record_indices'] = emitted_indices
        result['complete_family_record_count'] = ordinal
    output.write_text(json.dumps(result, indent=2) + '\n')
    return dict(records=len(records), kernel_checked=False,
                output_sha256=hashlib.sha256(output.read_bytes()).hexdigest())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bank', choices=['A', 'R'], required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--record-index', type=int, action='append',
                        help='emit only selected original family records; repeat for bounded batches')
    args = parser.parse_args()
    print(json.dumps(produce(args.bank, args.output, args.record_index)), flush=True)
