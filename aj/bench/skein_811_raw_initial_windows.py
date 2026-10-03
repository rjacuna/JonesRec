"""Exact initial residuals from pinned cached Laurent polynomials.

F(n)=cached J(n+1); the stored Ahat coordinate x acts as q^n.
This checks integer polynomial identities, not cached-value provenance in Lean.
Run with sage -python through aj/memory_guard.py.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'skein'))
from import_cache import parse
from sage.all import PolynomialRing, ZZ


def pin(path):
    return dict(path=str(path.relative_to(ROOT)),
                sha256=hashlib.sha256(path.read_bytes()).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists():
        raise ValueError('preserve immutable window evidence')
    started = time.perf_counter()
    rawpath = ROOT / 'out/qholo/8_11_ahat.json'
    cachepath = ROOT / 'out/ladder/8_11_cjones.json'
    rawpin, cachepin = pin(rawpath), pin(cachepath)
    if rawpin['sha256'] != '519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41':
        raise ArithmeticError('stored raw Ahat changed')
    rows = json.loads(rawpath.read_text())['coefficients']
    data = json.loads(cachepath.read_text())
    values = {n: parse(data['values'][str(n)]['J_normalised_q']) for n in range(1, 23)}
    ring = PolynomialRing(ZZ, 'q')

    def shifted(poly):
        lo = min(poly)
        return lo, ring({e-lo: c for e, c in poly.items() if c})

    sequence = {n: shifted(poly) for n, poly in values.items()}
    records = []
    for n in range(9):
        coefficients = [{} for _ in range(14)]
        for b, j, e, c in rows:
            power = e + j*n
            coefficients[b][power] = coefficients[b].get(power, 0) + c
        terms = []
        for b, coefficient in enumerate(coefficients):
            coefficient = {e:c for e,c in coefficient.items() if c}
            if not coefficient:
                continue
            shift, polynomial = shifted(coefficient)
            seqshift, seqpoly = sequence[n+b+1]
            terms.append((shift+seqshift, polynomial*seqpoly))
        minimum = min(e for e, _ in terms)
        residual = sum((polynomial.shift(e-minimum) for e, polynomial in terms), ring.zero())
        # An added order-zero coefficient 1 must change the checked identity.
        mutation = sequence[n+1][1]
        if not mutation:
            raise ArithmeticError('coefficient mutation not detectable')
        record = dict(index=n, cached_colors=[n+1,n+14],
                      exact_integer_laurent_zero=not bool(residual),
                      residual_terms=len(residual.dict()), coefficient_mutation_rejected=True)
        records.append(record)
        print(json.dumps(record), flush=True)
        if residual:
            raise ArithmeticError('cached raw initial residual is nonzero')
    report = dict(schema='811.raw.initial.cached.exact.windows.v1', raw=rawpin, cache=cachepin,
                  convention='F(n)=J(n+1); stored x=q^n', windows=records,
                  exact_integer_polynomial_identities=True,
                  cached_values_bound_to_actual_Lean_sequence=False,
                  Lean_initial_residual_zeros_proved=False, ann_all_proved=False,
                  seconds=time.perf_counter()-started)
    args.output.write_text(json.dumps(report, indent=2)+'\n')


if __name__ == '__main__':
    main()
