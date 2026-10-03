"""Independent syntactic replay of shared22 grouping, not an Ann checker.

Normalize row/scalar syntax into sparse formal coefficient monomials. No Sage,
source recurrence, bank invariance, sample-to-char0 inference or numeric chart.
"""
import argparse
import collections
import copy
import hashlib
import json
from pathlib import Path
import time

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT/'out/holonomic_source/parallel_811'


def add_maps(maps):
    out = collections.Counter()
    for entries in maps:
        for term, coefficient in entries.items():
            out[term] += coefficient
    return {term: c for term, c in out.items() if c}


def normalize(nodes, output):
    if type(nodes) is not list or type(output) is not int or not 0 <= output < len(nodes):
        raise ArithmeticError('invalid circuit/output type')
    values = []
    for index, node in enumerate(nodes):
        if type(node) is not dict or type(node.get('op')) is not str:
            raise ArithmeticError('invalid node type')
        op = node['op']
        def prior(k):
            if type(k) is not int or not 0 <= k < index:
                raise ArithmeticError('non-topological circuit')
            return values[k]
        if op == 'immutable_source_recipe':
            value = ('recipe', node['input']['sha256'])
        elif op == 'basis_row':
            if type(node['dimension']) is not int or type(node['coordinate']) is not int or node['dimension'] != 1319 or node['coordinate'] != 0:
                raise ArithmeticError('initial physical row changed')
            value = {('W', 0): 1}
        elif op == 'shift_parameter':
            base = prior(node['input'])
            if node['variable'] != 'N':
                raise ArithmeticError('wrong shift variable')
            if isinstance(base, dict):
                if node['substitution'] != 'v*N' or len(base) != 1:
                    raise ArithmeticError('wrong physical shift')
                ((kind, step), coeff), = base.items()
                if kind != 'W' or coeff != 1:
                    raise ArithmeticError('nonliteral physical shift')
                value = ('shifted_W', step)
            else:
                if base[0] != 'raw_block':
                    raise ArithmeticError('wrong shifted scalar')
                shift = node['substitution']
                if not shift.startswith('v^') or not shift.endswith('*N'):
                    raise ArithmeticError('wrong raw coefficient substitution')
                i = int(shift[2:-2])
                value = {(('raw', i, base[1]),): 1}
        elif op == 'physical_source_reduce':
            if type(node['physical_offset']) is not int or not 1 <= node['physical_offset'] <= 22:
                raise ArithmeticError('invalid physical offset')
            base = prior(node['input'])
            recipe = prior(node['recipe'])
            if base != ('shifted_W', node['physical_offset']-1) or recipe[0] != 'recipe':
                raise ArithmeticError('physical source chain changed')
            value = {('W', node['physical_offset']): 1}
        elif op == 'unresolved_chart_coefficient':
            if not node['name'].startswith('-a_'):
                raise ArithmeticError('wrong target coefficient')
            value = {(('a', int(node['name'][3:])),): -1}
        elif op == 'integer':
            if type(node['value']) is not int:
                raise ArithmeticError('invalid integer coefficient')
            value = {(): node['value']}
        elif op == 'raw_coefficient_block':
            if type(node['order']) is not int or not 0 <= node['order'] < 14:
                raise ArithmeticError('invalid raw order')
            value = ('raw_block', node['order'])
        elif op == 'scalar_mul':
            a, b = prior(node['left']), prior(node['right'])
            value = add_maps([{tuple(sorted(x+y)): cx*cy} for x, cx in a.items() for y, cy in b.items()])
        elif op == 'scalar_sum':
            value = add_maps([prior(k) for k in node['inputs']])
        elif op == 'row_scale':
            a, b = prior(node['coefficient']), prior(node['row'])
            value = add_maps([{(y, x): cx*cy} for x, cx in a.items() for y, cy in b.items()])
        elif op == 'row_sum':
            value = add_maps([prior(k) for k in node['inputs']])
        elif op == 'unresolved_source_bank':
            value = ('bank', node['rows'], node['dimension'])
        elif op == 'unresolved_chart_vector':
            value = ('ell', node['length'])
        elif op == 'source_row_combination':
            bank, ell = prior(node['bank']), prior(node['coefficients'])
            if bank != ('bank', 239, 1319) or ell != ('ell', 239):
                raise ArithmeticError('generic bank scope changed')
            value = {(('B', k), (('ell', k),)): 1 for k in range(239)}
        elif op == 'row_sub':
            a, b = prior(node['left']), prior(node['right'])
            value = add_maps([a, {k: -v for k, v in b.items()}])
        else:
            raise ArithmeticError('unsupported circuit operation '+op)
        values.append(value)
    return values[output]


def expected():
    result = {}
    for i in range(10):
        for d in range(14):
            monomial = (('raw', i, d),) if i == 9 else tuple(sorted((('a', i), ('raw', i, d))))
            result[(('W', i+d), monomial)] = 1 if i == 9 else -1
    result.update({(('B', k), (('ell', k),)): -1 for k in range(239)})
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--input', type=Path, default=OUT/'skein_811_shared22_closure_circuit.json')
    ap.add_argument('--output', type=Path, default=OUT/'skein_811_shared22_closure_readback.json')
    args = ap.parse_args()
    if args.output.exists():
        raise ValueError('preserve immutable readback')
    start = time.perf_counter()
    payload = json.loads(args.input.read_text())
    nodes, output = payload['nodes'], payload['output']
    if normalize(nodes, output) != expected():
        raise ArithmeticError('grouped circuit does not equal literal closure combination')
    # Each actual physical link is indispensable to the correct shift indexing.
    rejected = 0
    for k, n in enumerate(nodes):
        if n['op'] == 'physical_source_reduce':
            changed = copy.deepcopy(nodes)
            changed[k]['physical_offset'] += 1
            try:
                accepted = normalize(changed, output) == expected()
            except ArithmeticError:
                accepted = False
            if accepted:
                raise ArithmeticError('physical shift mutation accepted')
            rejected += 1
    # Positive and negative coefficient/sign and bank-cardinality mutations.
    for operation, field, value in [('integer', 'value', -1),
                                    ('unresolved_chart_coefficient', 'name', '-a_8'),
                                    ('unresolved_source_bank', 'rows', 384)]:
        changed = copy.deepcopy(nodes)
        k = next(k for k, n in enumerate(changed) if n['op'] == operation)
        changed[k][field] = value
        try:
            accepted = normalize(changed, output) == expected()
        except ArithmeticError:
            accepted = False
        if accepted:
            raise ArithmeticError('closure scope/sign mutation accepted')
        rejected += 1
    malformed = 0
    for operation, field in [('physical_source_reduce', 'input'), ('raw_coefficient_block', 'order'),
                             ('integer', 'value'), ('physical_source_reduce', 'physical_offset')]:
        changed = copy.deepcopy(nodes)
        k = next(k for k, n in enumerate(changed) if n['op'] == operation)
        changed[k][field] = True
        try:
            normalize(changed, output)
        except ArithmeticError:
            malformed += 1
        else:
            raise ArithmeticError('boolean masquerading as integer accepted')
    for invalid_output in [True, -1, len(nodes), 0.0]:
        try:
            normalize(nodes, invalid_output)
        except ArithmeticError:
            malformed += 1
        else:
            raise ArithmeticError('malformed output accepted')
    report = dict(schema='811.shared22.closure.syntactic.readback.v1',
        input_sha256=hashlib.sha256(args.input.read_bytes()).hexdigest(),
        formal_target_terms=140, formal_source_terms=239, exact_grouping_normal_form=True,
        physical_link_mutations_rejected=22, total_mutations_rejected=rejected,
        strict_type_malformed_inputs_rejected=malformed,
        physical_reduction_identities_checked=False, generic_chart_supplied=False,
        no_rational_field_expansion=True, kernel_checked=False, ann_all_proved=False,
        seconds=time.perf_counter()-start)
    args.output.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
