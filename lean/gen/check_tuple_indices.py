"""Bind the audited Python tuple formulas and backend calls to Lean laws.

This is a source-correspondence check, not a verified Python interpreter.
The return expressions are checked symbolically (AST equality), independently
of any finite examples. Lean proves the associated laws for arbitrary sizes.
"""
import ast
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RUNTIME = ROOT / 'twobridge' / 'symbolic_fusion_runtime'

RETURNS = {
    'next_colors': (['colors[:p-1] + (colors[p], colors[p-1]) + colors[p+1:]',
                     'colors[:p] + (one, one) + colors[p:]',
                     'colors[:p] + colors[p+2:]'], ['Producer.nextColors_cableAction']),
    'crossing_context': (['state[0], None, None',
                         'state[k-2], state[k-3] if k >= 3 else colors[0], state[k-1]'],
                        ['crossing_reads']),
    'previous': (['state[p-2] if p > 1 else colors[0]'], ['cup_reads', 'cap_reads']),
    'replace': (['state[:position] + (value,) + state[position+1:]'],
                ['FuseLocal.replace_length', 'replace_other']),
    'cup_head': (['(zero, colors[0]) + state if colors else (zero,)'], ['cup_reads']),
    'cup_insert': (['state[:p-1] + (channel, previous_color) + state[p-1:]'], ['insert_length']),
    'cap_context': (['None, state[0], None', 'previous(colors, state, p), state[p-1], state[p]'],
                    ['cap_reads']),
    'cap_remove': (['state[2:] if len(colors) > 2 else ()', 'state[:p-1] + state[p+1:]'],
                   ['cap_reads', 'terminal_cap', 'remove_length']),
    'BlockLayout.split': (['state[:p-1], state[p-1:p+n-2], state[p+n-2:]'], ['block_slices']),
    'BlockLayout.parameters': ([
        '(prefix[-1] if prefix else self.colors[0], '
        'self.block[0] if stage == 0 else local[stage-1], '
        'local[stage], self.block[stage+1], '
        'suffix[0] if stage == self.n-2 else local[stage+1])'],
        ['stage_reads', 'integer_offsets', 'FuseLocal.parameters_global_indices']),
    'BlockLayout.join': (['prefix + local + suffix'], ['FuseLocal.join_split']),
    'BlockLayout.channel': (['self.colors[self.p] if self.n == 1 else state[self.p+self.n-3]'],
                            ['block_channel_reads']),
    'BlockLayout.norm_parts': ([
        '(self.colors[0], zip(self.colors[1:self.p], prefix), '
        'self.block[0], zip(self.block[1:], local), suffix[0], '
        'zip(self.colors[self.p+self.n:], suffix[1:]))'], ['norm_zip_lengths']),
}

GUARDS = {
    'check_state': ['len(state) != max(0, len(colors) - 1)'],
    'event_layout': [
        'not isinstance(event, (tuple, list)) or not event',
        "kind not in ('crossing', 'cup', 'cap') or len(args) != arity",
        'type(p) is not int',
        'not 1 <= p < len(colors) or type(args[1]) is not int or args[1] not in (-1, 1)',
        'not 0 <= p <= len(colors)', 'not 0 <= p or p + 1 >= len(colors)',
        'colors[p] != colors[p + 1]'],
    'previous': ['type(p) is not int or not 1 <= p <= len(colors)'],
    'replace': ['not 0 <= position < len(state)'],
    'cup_insert': ['type(p) is not int or not 1 <= p <= len(state)+1'],
    'BlockLayout.__init__': ['type(p) is not int or type(n) is not int or not 1 <= p or not 1 <= n or p+n > len(colors)'],
    'BlockLayout.check_group': ['len(prefix) != self.p-1 or len(local) != self.n-1 or len(suffix) != len(self.colors)-self.p-self.n+1'],
    'BlockLayout.parameters': ['type(stage) is not int or not 0 <= stage < self.n-1'],
}

CALLS = {
    ('generic.py', 'serial_step'): ['TI.event_layout', 'TI.crossing_context', 'TI.replace',
        'TI.cup_head', 'TI.previous', 'TI.cup_insert', 'TI.cap_context', 'TI.cap_remove', 'TI.next_colors'],
    ('generic.py', 'norm_ratio'): ['TI.check_state'],
    ('kernels.py', 'transitions'): ['TI.event_layout', 'TI.crossing_context', 'TI.replace',
        'TI.cup_head', 'TI.previous', 'TI.cup_insert', 'TI.cap_context', 'TI.cap_remove'],
    ('kernels.py', 'next_colors'): ['TI.event_layout', 'TI.next_colors'],
    ('kernels.py', '_recouple_task'): ['TI.BlockLayout', 'layout.parameters', 'TI.replace', 'layout.join'],
    ('run.py', 'fuse'): ['TI.BlockLayout', 'layout.split', 'layout.parameters', 'TI.replace', 'layout.join'],
    ('run.py', 'block_channel'): ['TI.BlockLayout'],
    ('run.py', 'fused_norm'): ['TI.BlockLayout'],
    ('resident.py', 'fuse_local'): ['TI.BlockLayout', 'layout.split', 'layout.parameters', 'TI.replace', 'layout.join'],
    ('resident.py', 'actor'): ['TI.BlockLayout', 'layout.split', 'G.serial_step'],
    ('native_transport.py', 'recouple_task'): ['TI.BlockLayout', 'layout.parameters', 'TI.replace', 'layout.join'],
}

HELPER_CALLS = {
    'next_colors': ['event_layout'],
    'crossing_context': ['event_layout', 'check_state'],
    'previous': ['check_state'],
    'cup_head': ['check_state'],
    'cap_context': ['event_layout', 'check_state', 'previous'],
    'cap_remove': ['event_layout', 'check_state'],
    'BlockLayout.split': ['check_state'],
    'BlockLayout.parameters': ['self.check_group'],
    'BlockLayout.join': ['self.check_group'],
    'BlockLayout.channel': ['check_state'],
    'BlockLayout.norm_parts': ['self.split'],
}


def functions(tree):
    result = {}
    for node in tree.body:
        if isinstance(node, ast.FunctionDef):
            result[node.name] = node
        elif isinstance(node, ast.ClassDef):
            result.update({node.name + '.' + f.name: f for f in node.body if isinstance(f, ast.FunctionDef)})
    return result


def canonical(node):
    return ast.dump(node, include_attributes=False)


def check():
    files = {name: (RUNTIME/name).read_bytes() for name in
             ('tuple_indices.py', 'generic.py', 'kernels.py', 'run.py', 'resident.py', 'native_transport.py')}
    trees = {name: functions(ast.parse(data)) for name, data in files.items()}
    for name, (expected, _) in RETURNS.items():
        actual = [canonical(n.value) for n in sorted(ast.walk(trees['tuple_indices.py'][name]), key=lambda n: getattr(n, 'lineno', 0)) if isinstance(n, ast.Return)]
        wanted = [canonical(ast.parse(e, mode='eval').body) for e in expected]
        if actual != wanted:
            raise ValueError('tuple expression differs from proved contract: ' + name)
    for name, expected in GUARDS.items():
        nodes = sorted(ast.walk(trees['tuple_indices.py'][name]), key=lambda n: getattr(n, 'lineno', 0))
        actual = [canonical(n.test) for n in nodes if isinstance(n, ast.If) and any(isinstance(s, ast.Raise) for s in n.body)]
        wanted = [canonical(ast.parse(e, mode='eval').body) for e in expected]
        if actual != wanted:
            raise ValueError('tuple guard differs from proved contract: ' + name)
    for name, required in HELPER_CALLS.items():
        node = trees['tuple_indices.py'][name]
        calls = {ast.unparse(n.func) for n in ast.walk(node) if isinstance(n, ast.Call)}
        if not set(required) <= calls:
            raise ValueError('tuple helper bypasses guard: ' + name)
    for (file, function), required in CALLS.items():
        node = trees[file][function]
        calls = {ast.unparse(n.func) for n in ast.walk(node) if isinstance(n, ast.Call)}
        if not set(required) <= calls:
            raise ValueError('backend bypasses shared tuple contract: ' + file + ':' + function)
        for access in ast.walk(node):
            if isinstance(access, ast.Subscript) and isinstance(access.value, ast.Name) and access.value.id in ('state', 'local', 's', 'prefix', 'suffix', 'block'):
                raise ValueError('backend has a duplicated tuple index: ' + file + ':' + function)
    # Pin the complete reviewed bodies as well: checking return expressions
    # alone would miss an added assignment or a reordered validation step.
    contract = json.loads(Path(__file__).with_name('tuple_index_source_contract.json').read_text())
    helper_hash = hashlib.sha256(canonical(ast.parse(files['tuple_indices.py'])).encode()).hexdigest()
    if helper_hash != contract['helper_ast_sha256']:
        raise ValueError('helper body differs from proved contract')
    for (file, function) in CALLS:
        digest = hashlib.sha256(canonical(trees[file][function]).encode()).hexdigest()
        if digest != contract['functions'][file + ':' + function]:
            raise ValueError('backend body differs from proved contract: ' + file + ':' + function)
    return {
        'scope': 'AST correspondence of shared index formulas and backend routing; Lean supplies universal bounds. Not a verified Python interpreter.',
        'sources': {str((RUNTIME/name).relative_to(ROOT)): hashlib.sha256(data).hexdigest() for name, data in files.items()},
        'formulas': {name: {'expressions': expressions, 'theorems': laws} for name, (expressions, laws) in RETURNS.items()},
        'guards': GUARDS,
        'helper_guard_calls': HELPER_CALLS,
        'reviewed_source_contract': contract,
        'backend_functions': len(CALLS),
        'proof_endpoints': ['TupleIndexSafety.production_safe', 'TupleIndexSafety.fusion_prefix_safe'],
    }


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
