"""Check the reviewed source-to-Lean minimization correspondence.

AST fingerprints bind the reviewed Python operations to this contract. Lean
checks the mathematical operation theorems separately. This is not a proof
of Python, Sage, or external solver execution, nor of backend completeness.
"""
import ast
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CONTRACT = ROOT / 'minimality' / 'correspondence.json'


def resolve(tree, path):
    for name in path.split('.'):
        matches = [node for node in tree.body
                   if isinstance(node, (ast.FunctionDef, ast.ClassDef)) and node.name == name]
        if len(matches) != 1:
            raise ValueError('Missing or ambiguous operation: ' + path)
        tree = matches[0]
    return tree


def fingerprint(node):
    return hashlib.sha256(ast.dump(node, include_attributes=False).encode()).hexdigest()


def check_sources(overrides=None):
    contract = json.loads(CONTRACT.read_text())
    trees = {}
    for binding in contract['bindings']:
        source = binding['source']
        if source not in trees:
            text = (overrides or {}).get(source)
            trees[source] = ast.parse(text if text is not None else (ROOT / source).read_text())
        node = resolve(trees[source], binding['operation'])
        if fingerprint(node) != binding['ast_sha256']:
            raise ValueError('Unreviewed minimization operation: ' + source + ':' + binding['operation'])
        for target in binding['lean']:
            text = (ROOT / target['source']).read_text()
            name = target['declaration']
            if not any(marker + name in text for marker in ('theorem ', 'lemma ', 'def ', 'structure ')):
                raise ValueError('Missing Lean declaration: ' + name)
    return {'scope': contract['scope'], 'operation_bindings': len(contract['bindings']),
            'sources': sorted(trees), 'status': 'reviewed-source-matches'}


if __name__ == '__main__':
    print(json.dumps(check_sources(), indent=2))
