"""Replay original leaf denominator factors independently of Sage.

A factorization is an exact polynomial identity, not a nonvanishing proof.
Only reachable leaves supply obligations for the exported reduction circuit.
"""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path


def polynomial(terms):
    result = {}
    for exponent, value in terms:
        if (not isinstance(exponent, list) or len(exponent) != 3 or
                any(type(i) is not int or i < 0 for i in exponent)):
            raise ValueError('invalid exponent')
        if type(value) not in {str, int}:
            raise ValueError('invalid rational coefficient')
        coefficient = Fraction(value)
        key = tuple(exponent)
        if not coefficient or key in result:
            raise ValueError('zero or duplicate coefficient')
        result[key] = coefficient
    return result


def multiply(a, b):
    result = {}
    for e, c in a.items():
        for f, d in b.items():
            key = tuple(e[i] + f[i] for i in range(3))
            result[key] = result.get(key, Fraction(0)) + c * d
    return {e: c for e, c in result.items() if c}


def reachable(nodes, output):
    seen, stack = set(), [output]
    while stack:
        i = stack.pop()
        if type(i) is not int or not 0 <= i < len(nodes):
            raise ValueError('invalid graph reference')
        if i in seen:
            continue
        seen.add(i)
        n = nodes[i]
        if n['op'] != 'rational_leaf':
            if n['op'] not in {'add', 'mul'}:
                raise ValueError('unknown graph operation')
            for child in [n['left'], n['right']]:
                if type(child) is not int or not 0 <= child < i:
                    raise ValueError('non-topological graph')
                stack.append(child)
    return seen


def check(data):
    results = []
    for packet in data['packets']:
        blob = Path(packet['path']).read_bytes()
        if hashlib.sha256(blob).hexdigest() != packet['sha256']:
            raise ValueError('changed original packet')
        original = json.loads(blob)
        leaves = {i: n for i, n in enumerate(original['nodes']) if n['op'] == 'rational_leaf'}
        used = reachable(original['nodes'], original['output'])
        seen = set()
        active = []
        for entry in packet['leaves']:
            i = entry['node']
            if type(i) is not int or i not in leaves or i in seen:
                raise ValueError('invalid or duplicate leaf')
            seen.add(i)
            denominator = polynomial(leaves[i]['denominator'])
            if denominator != polynomial(entry['original_denominator']):
                raise ValueError('changed original denominator')
            unit = Fraction(entry['unit'])
            if not unit:
                raise ValueError('zero factorization unit')
            product = {(0, 0, 0): unit}
            for factor in entry['factors']:
                power = factor['power']
                if type(power) is not int or not 0 < power <= 100:
                    raise ValueError('invalid factor power')
                p = polynomial(factor['polynomial'])
                if not p:
                    raise ValueError('zero factor')
                for _ in range(power):
                    product = multiply(product, p)
            if product != denominator:
                raise ValueError('factor product differs from original denominator')
            if i in used:
                active.append(i)
        if seen != set(leaves):
            raise ValueError('incomplete denominator inventory')
        results.append({'packet_sha256': packet['sha256'], 'all_leaf_factors_checked': len(seen),
                        'reachable_leaf_nodes': active})
    return {'packets': results, 'exact_factor_products_replayed': True,
            'nonvanishing_kernel_proved': False, 'ann_all_proved': False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('artifact', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if args.output.exists():
        raise FileExistsError('preserve completed factor readback')
    blob = args.artifact.read_bytes()
    result = check(json.loads(blob))
    result['artifact_sha256'] = hashlib.sha256(blob).hexdigest()
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
