"""Small exact comparisons with the actual run.fused_norm function body.

Only that AST function is loaded from run.py; its orchestration is never run.
The reference is a recursively evaluated binary tree with integer colours.
"""
import ast
import hashlib
import importlib.util
import json
import sys
from functools import lru_cache
from pathlib import Path
from sage.all import QQ

ROOT = Path(__file__).resolve().parents[2]
RUNTIME = ROOT / 'twobridge/symbolic_fusion_runtime'
spec = importlib.util.spec_from_file_location('generic', RUNTIME / 'generic.py')
g = importlib.util.module_from_spec(spec)
sys.modules['generic'] = g
spec.loader.exec_module(g)
source = RUNTIME / 'run.py'
node = next(n for n in ast.parse(source.read_text()).body
            if isinstance(n, ast.FunctionDef) and n.name == 'fused_norm')
namespace = {name: getattr(g, name) for name in ('Rat', 'theta', 'delta')}
# Specialize the external boundary labels as well as the input colors.
namespace.update(aa=g.label(2), bb=g.label(1))
exec(compile(ast.Module(body=[node], type_ignores=[]), str(source), 'exec'), namespace)
fused_norm = namespace['fused_norm']
A = QQ(2)


def qi(n):
    return (A**(2*n) - A**(-2*n)) / (A**2 - A**-2)


@lru_cache(None)
def fact(n):
    assert n >= 0
    result = QQ(1)
    for i in range(1, n+1):
        result *= qi(i)
    return result


def delta(n):
    return (-1)**n * qi(n+1)


def theta(a, b, c):
    assert (a+b+c) % 2 == 0 and abs(a-b) <= c <= a+b
    m, n, p = (a+b-c)//2, (b+c-a)//2, (a+c-b)//2
    return ((-1)**(m+n+p) * fact(m+n+p+1)*fact(m)*fact(n)*fact(p)
            / (fact(m+n)*fact(n+p)*fact(m+p)))


def comb(items):
    tree = items[0]
    for item in items[1:]:
        tree = (tree, item)
    return tree


def labellings(shape):
    if isinstance(shape, int):
        return [(shape, None, None)]
    result = []
    for left in labellings(shape[0]):
        for right in labellings(shape[1]):
            for z in range(abs(left[0]-right[0]), left[0]+right[0]+1, 2):
                result.append((z, left, right))
    return result


def channels(tree):
    z, left, right = tree
    return [] if left is None else channels(left)+channels(right)+[z]


def gram(tree):
    z, left, right = tree
    if left is None:
        return QQ(1)
    return gram(left)*gram(right)*theta(left[0], right[0], z)/delta(z)


checks = []
for length in range(3, 6):
    colors = [2]*length
    for p in range(1, length):
        for n in range(1, length-p+1):
            shape = comb([comb(colors[:p]), comb(colors[p:p+n]), *colors[p+n:]])
            trees = [t for t in labellings(shape) if t[0] == 2]
            selected = sorted({0, len(trees)//2, len(trees)-1})
            for index in selected:
                tree = trees[index]
                state = channels(tree)
                actual = fused_norm(tuple(map(g.label, colors)), tuple(map(g.label, state)), p, n)
                actual = QQ(actual(A=A, u=A**2, v=A))
                expected = gram(tree)*delta(2)/theta(2, 2, 2)
                assert actual == expected, (colors, state, p, n, actual, expected)
                checks.append({'colors': colors, 'state': state, 'p': p, 'n': n,
                               'value': str(expected)})

paths = [source, RUNTIME/'generic.py', Path(__file__).resolve()]
record = {'status': 'passed', 'count': len(checks), 'checks': checks,
          'sources': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                      for p in paths},
          'assurance': 'Finite exact Sage comparisons at A=2, a=2, b=1; '
                       'external aa/bb specialized before evaluation; not a universal Python '
                       'refinement or affine specialization proof.'}
(ROOT/'lean/validation/skeinuv-production-tree-sage-2026-10-20.json').write_text(
    json.dumps(record, indent=2)+'\n')
print('SAGE_PRODUCTION_TREE_PASS', len(checks))
