"""Replay a portable physical-reduction DAG over exact integer polynomials.

No Sage objects or producer rational-field evaluator are used. Fractions are
cleared structurally, without cancellation. A zero numerator establishes the
proposed rational identity only where every original leaf denominator is
nonzero; source bindings and those evaluation guards remain Lean obligations.
"""
import argparse
import hashlib
import json
from pathlib import Path


def add(a, b):
    result = a.copy()
    for exponent, coefficient in b.items():
        result[exponent] = result.get(exponent, 0) + coefficient
        if result[exponent] == 0:
            del result[exponent]
    return result


def multiply(a, b):
    result = {}
    for exponent, coefficient in a.items():
        for other, value in b.items():
            key = tuple(exponent[i] + other[i] for i in range(3))
            result[key] = result.get(key, 0) + coefficient * value
    return {key: value for key, value in result.items() if value}


def polynomial(terms):
    result = {}
    for term in terms:
        if not isinstance(term, list) or len(term) != 2:
            raise ValueError('invalid polynomial term')
        exponent, coefficient = term
        if (not isinstance(exponent, list) or len(exponent) != 3 or
                any(type(i) is not int or i < 0 for i in exponent) or
                type(coefficient) is not int or coefficient == 0):
            raise ValueError('invalid integer polynomial coordinate')
        key = tuple(exponent)
        if key in result:
            raise ValueError('duplicate polynomial coordinate')
        result[key] = coefficient
    return result


def degree(p):
    return [max((key[i] for key in p), default=0) for i in range(3)]


def mass(p):
    return sum(abs(value) for value in p.values())


def plus_degree(a, b):
    return [a[i] + b[i] for i in range(3)]


def replay(data):
    values, bounds = [], []
    for index, node in enumerate(data['nodes']):
        operation = node['op']
        if operation == 'rational_leaf':
            numerator = polynomial(node['numerator'])
            denominator = polynomial(node['denominator'])
            if not denominator:
                raise ValueError('identically zero leaf denominator')
            bound = degree(numerator), mass(numerator), degree(denominator), mass(denominator)
        elif operation in {'add', 'mul'}:
            left, right = node['left'], node['right']
            if any(type(i) is not int or not 0 <= i < index for i in [left, right]):
                raise ValueError('DAG must be strictly topological')
            an, ad = values[left]
            bn, bd = values[right]
            a, b = bounds[left], bounds[right]
            denominator = multiply(ad, bd)
            if operation == 'add':
                numerator = add(multiply(an, bd), multiply(bn, ad))
                nd = [max(x, y) for x, y in zip(plus_degree(a[0], b[2]), plus_degree(b[0], a[2]))]
                nm = a[1] * b[3] + b[1] * a[3]
            else:
                numerator = multiply(an, bn)
                nd, nm = plus_degree(a[0], b[0]), a[1] * b[1]
            bound = nd, nm, plus_degree(a[2], b[2]), a[3] * b[3]
        else:
            raise ValueError('unsupported operation')
        if (any(x > y for x, y in zip(degree(numerator), bound[0])) or
                mass(numerator) > bound[1] or
                any(x > y for x, y in zip(degree(denominator), bound[2])) or
                mass(denominator) > bound[3]):
            raise ArithmeticError('structural bound violated')
        values.append((numerator, denominator))
        bounds.append(bound)
    output = data['output']
    if type(output) is not int or not 0 <= output < len(values):
        raise ValueError('invalid output coordinate')
    numerator, denominator = values[output]
    if numerator:
        raise ArithmeticError('exact cleared numerator is nonzero')
    if not denominator:
        raise ArithmeticError('cleared denominator is identically zero')
    nd, nm, dd, dm = bounds[output]
    report = data['report']
    declared_degree = report['naive_tree_clear_numerator_degree_bound']
    declared_mass = report['naive_tree_clear_numerator_mass_bits_bound']
    if (not isinstance(declared_degree, list) or len(declared_degree) != 3 or
            any(type(i) is not int or i < 0 for i in declared_degree) or
            type(declared_mass) is not int or declared_mass < 0):
        raise ValueError('invalid declared symbolic bounds')
    if any(a > b for a, b in zip(nd, declared_degree)):
        raise ArithmeticError('producer degree bound too small')
    if nm.bit_length() > declared_mass:
        raise ArithmeticError('producer mass bound too small')
    return dict(status='portable_exact_integer_reduction_identity_replayed',
        nodes=len(values), output=output, structural_numerator_degree_bound=nd,
        structural_numerator_mass_bits=nm.bit_length(),
        structural_denominator_degree_bound=dd,
        structural_denominator_mass_bits=dm.bit_length(),
        exact_denominator_terms=len(denominator),
        cleared_numerator_zero=True, original_denominator_guards_required=True,
        source_leaves_kernel_bound=False, source_relation_kernel_proved=False,
        ann_all_proved=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('artifact', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if args.output.exists():
        raise FileExistsError('preserve completed replay')
    blob = args.artifact.read_bytes()
    report = replay(json.loads(blob))
    report['artifact_sha256'] = hashlib.sha256(blob).hexdigest()
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
