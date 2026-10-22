"""Reviewable AST binding of production operations to their Lean constructs.

Lean proves the algebraic operations. This checker establishes that the
reviewed Python source still has those operations and operand order; it is
not a verified Python/Sage interpreter or a checkpoint correctness proof.
"""
import ast
import hashlib
import json
from pathlib import Path

from check_tuple_indices import ROOT, RUNTIME, canonical, functions, check as check_indices

NORM = '''def fused_norm(colors,state,p,n):
 previous,prefix,a,block,terminal,suffix=TI.BlockLayout(colors,p,n).norm_parts(state)
 r=Rat()
 for color,total in prefix:r.mul(theta(previous,color,total)).mul(delta(total),-1);previous=total
 for b,total in block:r.mul(theta(a,b,total)).mul(delta(total),-1);a=total
 r.mul(theta(previous,a,terminal)).mul(delta(terminal),-1);previous=terminal
 for color,total in suffix:r.mul(theta(previous,color,total)).mul(delta(total),-1);previous=total
 r.mul(theta(aa,aa,bb+bb),-1).mul(delta(bb+bb));return r.value()
'''

EXPRESSIONS = {
    'weights[channel]': (
        'weights.get(channel,F(0))+value*right[state]*fused_norm(colors,state,p,n)',
        'ImplementedOperations.diagonal'),
    'weights': (
        "{channel:c*(-A**3)**d['framing'] for channel,c in weights.items() if c}",
        'ImplementedOperations.weight'),
    'moment': (
        'sum(c*(-G.power(ch+ch+2)-1/G.power(ch+ch+2))**j for ch,c in weights.items())',
        'ImplementedOperations.encircling; ImplementedOperations.normalized_moment'),
}

SOURCE_EXPRESSIONS = {
    ('contract', 'colors'): ('(aa,aa)', 'Serial.initial_admissible'),
    ('contract', 'states'): ('{(bb+bb,):F(1)}', 'Serial.initial_admissible'),
    ('compute_central', 'events'): ("d['diagram']['instructions']", 'Input.compile_source'),
    ('compute_central', 'cut'): (
        "next(i for i,e in enumerate(events) if e[0]=='block_loop')", 'Morse.cut'),
    ('compute_central', '(p, n)'): ('events[cut][1:]', 'Morse.Cable.compilePieces'),
}


def check_source(source):
    tree = ast.parse(source)
    fs = functions(tree)
    if canonical(fs['fused_norm']) != canonical(ast.parse(NORM).body[0]):
        raise ValueError('fused_norm differs from the certified four-loop product')
    assignments = [n for n in ast.walk(fs['compute_central']) if isinstance(n, ast.Assign)]
    for (function, target), (expression, _) in SOURCE_EXPRESSIONS.items():
        matches = [n for n in ast.walk(fs[function]) if isinstance(n, ast.Assign)
                   and any(ast.unparse(t) == target for t in n.targets)
                   and canonical(n.value) == canonical(ast.parse(expression, mode='eval').body)]
        if len(matches) != 1:
            raise ValueError('changed source binding: ' + function + ':' + target)
    for target, (expression, _) in EXPRESSIONS.items():
        matching = [n for n in assignments if any(ast.unparse(t) == target for t in n.targets)
                    and canonical(n.value) == canonical(ast.parse(expression, mode='eval').body)]
        if len(matching) != 1:
            raise ValueError('missing or changed certified operation: ' + target)
    # The paired contribution must be guarded by membership in the right
    # dictionary. This is the zero-extension convention used by Finsupp.
    guarded = [n for n in ast.walk(fs['compute_central']) if isinstance(n, ast.If)
               and canonical(n.test) == canonical(ast.parse('state in right', mode='eval').body)]
    if not any(any(isinstance(s, ast.Assign) and any(ast.unparse(t) == 'weights[channel]'
               for t in s.targets) for s in n.body) for n in guarded):
        raise ValueError('paired contribution lost its support-intersection guard')
    contract = json.loads(Path(__file__).with_name('operation_source_contract.json').read_text())
    for name, expected in contract['functions'].items():
        if hashlib.sha256(canonical(fs[name]).encode()).hexdigest() != expected:
            raise ValueError('operation body differs from reviewed correspondence: ' + name)
    return {
        'norm': 'ImplementedOperations.norm',
        'source': {function + ':' + target: {'expression': expression, 'theorem': theorem}
                   for (function, target), (expression, theorem) in SOURCE_EXPRESSIONS.items()},
        'assignments': {target: {'expression': expression, 'theorems': theorem}
                        for target, (expression, theorem) in EXPRESSIONS.items()},
        'whole_function_ast_contract': contract,
    }


def check():
    indices = check_indices()
    path = RUNTIME / 'run.py'
    source = path.read_bytes()
    return {
        'scope': __doc__.strip(),
        'source_sha256': {str(path.relative_to(ROOT)): hashlib.sha256(source).hexdigest()},
        'operations': check_source(source),
        'index_contract': indices,
        'serial': 'ImplementedOperations.serial',
        'fusion': 'ImplementedOperations.fusion',
        'trust_boundary': 'AST source correspondence plus Lean operation proofs; Python/Sage execution is not kernel-verified.',
    }


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
