"""Replay sparse parameter shifts against an immutable physical row.

This checks producer arithmetic only, and makes no annihilation claim.
Run with the repository memory guard; the default row is the small offset-one
checkpoint so that this gate does not repeat a large physical pullback.
"""
import argparse
import hashlib
import json
import time
from pathlib import Path

import sage.all  # Initialize the parents used by the saved Sage row.
from monomial_parameter_shift import ParameterShift
from streaming_sage_pickle import load


def digest(path):
    result = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(65536), b''):
            result.update(block)
    return result.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--row', type=Path, required=True)
    parser.add_argument('--sha256', required=True)
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args()
    before = digest(args.row)
    if before != args.sha256:
        raise ValueError('physical-row digest does not match the supplied checkpoint')
    payload = load(str(args.row))
    row = payload['row']
    field = row.base_ring()
    v, N = map(field, field.ring().gens())
    nonzero = [i for i, value in enumerate(row) if value]
    if not nonzero:
        raise ValueError('expected a nonzero physical row')
    indices = sorted({nonzero[(len(nonzero)-1)*j//11] for j in range(12)})
    forward = ParameterShift(field, 1)
    backward = ParameterShift(field, -1)
    checks = []
    for index in indices:
        value = row[index]
        start = time.perf_counter()
        reference = field(value.numerator()(v, v*N))/value.denominator()(v, v*N)
        reference_seconds = time.perf_counter()-start
        start = time.perf_counter()
        actual = forward(value)
        sparse_seconds = time.perf_counter()-start
        if actual != reference or backward(actual) != value:
            raise ArithmeticError(f'parameter shift failed at coordinate {index}')
        if actual + 1 == reference:
            raise ArithmeticError('coefficient mutation was not rejected')
        checks.append({'index': index, 'reference_seconds': reference_seconds,
            'sparse_seconds': sparse_seconds})
        print(json.dumps({'checked_coordinate': index}), flush=True)
    if digest(args.row) != before:
        raise ValueError('physical-row checkpoint changed during replay')
    report = {'scope': 'producer parameter-shift arithmetic; no Ann claim',
        'input': str(args.row.resolve()), 'sha256': before,
        'dimension': len(row), 'nonzero': len(nonzero),
        'exact_forward_checks': len(checks), 'exact_inverse_checks': len(checks),
        'mutation_rejections': len(checks), 'checks': checks}
    with args.report.open('x') as stream:
        json.dump(report, stream, indent=2)
        stream.write('\n')
    print(json.dumps(report), flush=True)


if __name__ == '__main__':
    main()
