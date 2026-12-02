"""Compare exact or modular sparse operator exports up to a scalar and Laurent monomials."""
import argparse
import json
from pathlib import Path

from pretty import from_json


def normalized_support(record, prime):
    operator = from_json(record if 'terms' not in record else {'coefficients': record['terms']})
    if prime is not None:
        operator = {key: value % prime for key, value in operator.items()}
    operator = {key: value for key, value in operator.items() if value}
    if not operator:
        return {}
    multiplier_min = min(j for _, j, _ in operator)
    parameter_min = min(e for _, _, e in operator)
    return {(b, j - multiplier_min, e - parameter_min): value
            for (b, j, e), value in operator.items()}


def compare(first, second):
    primes = {int(record['p']) for record in (first, second) if 'p' in record}
    if len(primes) > 1:
        raise ValueError('The exports use different primes.')
    prime = next(iter(primes), None)
    if prime is not None and prime < 2:
        raise ValueError('The modulus must be a prime.')
    a, b = (normalized_support(record, prime) for record in (first, second))
    if a.keys() != b.keys():
        return False
    if not a:
        return True
    anchor = min(a)
    differences = (a[key] * b[anchor] - b[key] * a[anchor] for key in a)
    return all(delta == 0 for delta in differences) if prime is None else all(delta % prime == 0 for delta in differences)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('first', type=Path)
    parser.add_argument('second', type=Path)
    args = parser.parse_args()
    try:
        first, second = (json.loads(path.read_text()) for path in (args.first, args.second))
        equal = compare(first, second)
    except (OSError, KeyError, ValueError) as error:
        parser.error(str(error))
    print('Equivalent' if equal else 'Different')
    return 0 if equal else 1


if __name__ == '__main__':
    raise SystemExit(main())
