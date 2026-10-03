"""Find prefix indices killed by every unchanged raw operator coefficient.

At index n, q^e Q^j specializes to q^(e+n*j). Exact integer collection
therefore detects content zeros independently of the sequence. This is
producer evidence only; the corresponding literal identities need Lean replay.
"""
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RAW = ROOT / 'out/qholo/8_11_ahat.json'
SHA = '519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41'


def collect_at(terms, index, order):
    rows = [{} for _ in range(order+1)]
    for d, j, e, c in terms:
        exponent = e+index*j
        rows[d][exponent] = rows[d].get(exponent, 0)+c
    return [{e: c for e, c in row.items() if c} for row in rows]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--max-index', type=int, default=12)
    args = ap.parse_args()
    if not 0 <= args.max_index <= 32:
        raise ValueError('bounded prefix analysis requires index 0..32')
    output = ROOT / ('out/holonomic_source/parallel_811/actual_raw_prefix_content_through'+
        str(args.max_index)+'.json')
    if output.exists():
        raise ValueError('preserve existing prefix-content evidence')
    raw = RAW.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SHA:
        raise ArithmeticError('raw operator fingerprint changed')
    terms = json.loads(raw)['coefficients']
    order = max(row[0] for row in terms)
    records = []
    for index in range(args.max_index+1):
        rows = collect_at(terms, index, order)
        nonzero = [(d, e, c) for d, row in enumerate(rows) for e, c in row.items()]
        records.append(dict(index=index, all_coefficients_zero=not nonzero,
            nonzero_counts=[len(row) for row in rows],
            nonzero_witness=None if not nonzero else list(min(nonzero))))
    first = next((r['index'] for r in records if not r['all_coefficients_zero']), None)
    report = dict(status='exact_integer_raw_prefix_content', raw_operator_sha256=SHA,
        literal_rows=len(terms), order=order, maximum_index=args.max_index,
        coefficient_convention='q^e Q^j -> q^(e+n*j)', records=records,
        consecutive_zero_prefix_length=first if first is not None else args.max_index+1,
        kernel_checked=False, ann_all_proved=False)
    output.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(artifact=str(output),
        consecutive_zero_prefix_length=report['consecutive_zero_prefix_length'],
        kernel_checked=False)), flush=True)


if __name__ == '__main__':
    main()
