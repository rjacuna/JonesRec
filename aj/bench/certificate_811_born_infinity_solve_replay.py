"""Check normalized row solves against the actual cached born infinity matrices.

The targets are synthesized from explicit rows, independently multiplied by
the immutable source matrices. This is an arithmetic gate, not an Ann proof.
"""
import hashlib
import json
from pathlib import Path
from sage.all import matrix, vector
from normalized_rational_solve import right_solve, NormalizedRowAction
from streaming_sage_pickle import load

ROOT = Path(__file__).resolve().parents[2]
CACHE = ROOT/'out/holonomic_source/parallel_811/actual_raw9_parameter_fiber_char0_v_N.sobj'
EXPECTED = 'e6388f57bb039611deee4ca910b02c173cc7c11f5bca3ad00da5ce51dc5d2930'


def main():
    with CACHE.open('rb') as stream:
        actual = hashlib.file_digest(stream, 'sha256').hexdigest()
    if actual != EXPECTED:
        raise ValueError('cached physical fiber changed')
    payload = load(str(CACHE))
    fields = payload['fiber_fields']
    F, q = fields['F'], fields['q']
    Mi = payload['born_fields']['Mi']
    v, N = map(F, F.ring().gens())
    action = NormalizedRowAction(F)
    expected = vector(F, [(v+i+1)/(N+i+2) if i % 3 == 0 else 0
        for i in range(11)])
    for order in [2, 3]:
        A = q**order*Mi-matrix.identity(F, 11)
        target = action(expected, A)
        answer = right_solve(target, A)
        if answer != expected:
            raise ArithmeticError('actual born infinity system recovered the wrong row')
        changed = vector(F, list(target))
        changed[0] += 1
        if action(answer, A) == changed:
            raise ArithmeticError('target mutation was not rejected')
        print(json.dumps({'scope': 'actual cached born infinity row solve',
            'cache_sha256': actual, 'order': order, 'coordinates': 11,
            'exact_expected_row': True, 'mutation_rejections': 1}), flush=True)


if __name__ == '__main__':
    main()
