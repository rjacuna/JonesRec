"""Source-level correspondence to the typed relative Reidemeister model.

This reads and parses source; it never imports or executes the producer.
The input domain is an embedded marked diagram with reciprocal port edges.
Full-module AST pins prevent unreviewed rebinding or extra mutations from
silently retaining this correspondence. This is not CPython verification.
"""
import ast
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CONTRACT = Path(__file__).with_name('enhancement_source_contract.json')

# Every expression below is connected to a finite checked port table or a
# generic algebraic law. Additional statements are covered by the AST pins.
OPERATIONS = [
    ('graph_bracket.py', 'simplify', 'nxt==h and w==(0,0)', 'R1: an empty marked monogon'),
    ('graph_bracket.py', 'simplify', '[(h,dest),tuple(others)]', 'R1 boundary reconnection'),
    ('graph_bracket.py', 'simplify', 'Poly.const(-1,-3 if a_loop else 3)', 'EnhancementPorts.r1_all'),
    ('relative_fusion.py', 'simplify_uncolored', 'metadata[h[0]]!=(1,1)', 'color-one guard'),
    ('relative_fusion.py', 'simplify_uncolored', 'metadata[nxt[0]]!=(1,1)', 'second color-one guard'),
    ('relative_fusion.py', 'simplify_uncolored', '-3 if {h[1],dest[1]} in ({0,1},{2,3}) else 3', 'EnhancementPorts.r1_all'),
    ('graph_bracket.py', 'simplify', 'end==h and h[0]!=nxt[0] and add(w,w2)==(0,0) and h[1]%2==dest[1]%2', 'EnhancementPorts.r2_all'),
    ('relative_fusion.py', 'simplify_uncolored', 'end==h and h[0]!=nxt[0] and G.add(w,w2)==(0,0) and h[1]%2==dest[1]%2', 'EnhancementPorts.r2_all'),
    ('graph_bracket.py', 'r3_faces', 'cur!=h or len(face)!=3 or len({v for v,j in face})!=3 or w!=(0,0)', 'simple marked triangular face'),
    ('graph_bracket.py', 'r3_faces', 'sum(j%2 for v,j in heads) not in (1,2)', 'exclude cyclic over/under patterns'),
    ('graph_bracket.py', 'r3_faces', 'heads[1][1]%2!=0 or heads[2][1]%2!=1', 'EnhancementPorts.r3_all domain'),
    ('graph_bracket.py', 'r3', '[H(C,c-1),H(C,c-2),H(A,a-1),H(A,a-2),H(B,b-1),H(B,b-2)]', 'EnhancementPorts.r3Before boundary'),
    ('graph_bracket.py', 'r3', '[H(A,a),H(B,b+1),H(B,b),H(C,c+1),H(C,c),H(A,a+1)]', 'EnhancementPorts.r3After boundary'),
    ('graph_bracket.py', 'r3', '[(H(A,a-1),H(B,b+2)),(H(B,b-1),H(C,c+2)),(H(C,c-1),H(A,a+2))]', 'EnhancementPorts.r3After internal edges'),
    ('graph_bracket.py', 'r3', 'add(add(w,pot.get(h[0],(0,0))),neg(pot.get(dest[0],(0,0))))', 'EnhancementPorts.transport_comp'),
    ('graph_bracket.py', 'reconnect', 'combine(total,w)', 'path-label concatenation'),
    ('graph_bracket.py', 'reconnect', '(start,inverse(total))', 'reciprocal oriented boundary edge'),
    ('graph_bracket.py', 'simplify', 'factor*factor_loops(loops)', 'preserve detached-loop factors'),
    ('relative_fusion.py', 'simplify_uncolored', 'factor*G.factor_loops(loops)*Poly.const(-1,exponent)', 'R1 and detached-loop factors'),
    ('graph_bracket.py', 'level_simplify', 'f*ff', 'Enhancement.Trace.preserves'),
    ('u_laurent_engine.py', 'compile_diagram', 'F.simplify_uncolored(edges, metadata)', 'initial R1/R2 pass'),
    ('u_laurent_engine.py', 'compile_diagram', 'G.level_simplify(edges, iterations=r3)', 'initial R3 search and reductions'),
    ('u_laurent_engine.py', 'compile_diagram', 'factor*extra', 'retain initial accumulated multiplier'),
    ('structural_burden.py', 'replay_moves', "face in G.r3_faces(e)", 'admissible-face replay guard'),
    ('structural_burden.py', 'replay_moves', "U.encode((G.Poly(U.decode(current['factor']))*extra).d)", 'retain accumulated multiplier'),
    ('structural_envelope.py', 'children', "U.encode((G.Poly(U.decode(spec['factor']))*extra).d)", 'retain accumulated multiplier'),
    ('enhanced_certification.py', 'select_plan', 'B.replay_moves(base,moves,selected)', 'complete selected move replay'),
]


def canonical(node):
    return ast.dump(node, include_attributes=False)


def check_sources(sources=None):
    contract = json.loads(CONTRACT.read_text())
    sources = sources or {name: (ROOT / 'twobridge' / name).read_text()
                          for name in contract['module_ast_sha256']}
    trees = {name: ast.parse(sources[name]) for name in contract['module_ast_sha256']}
    for name, tree in trees.items():
        actual = hashlib.sha256(canonical(tree).encode()).hexdigest()
        if actual != contract['module_ast_sha256'][name]:
            raise ValueError('Unreviewed module AST: ' + name)
    for name, function, expression, theorem in OPERATIONS:
        fs = [n for n in trees[name].body if isinstance(n, ast.FunctionDef) and n.name == function]
        if len(fs) != 1:
            raise ValueError('Missing or ambiguous function: ' + name + ':' + function)
        target = canonical(ast.parse(expression, mode='eval').body)
        if not any(canonical(n) == target for n in ast.walk(fs[0])):
            raise ValueError('Changed typed operation: ' + name + ':' + function + ':' + theorem)
    return {
        'scope': __doc__.strip(),
        'input_domain': contract['input_domain'],
        'operations': [{'source': name + ':' + function, 'expression': expression,
                        'correspondence': theorem}
                       for name, function, expression, theorem in OPERATIONS],
        'sha256': {name: hashlib.sha256(sources[name].encode()).hexdigest() for name in trees},
        'contract': contract,
    }


if __name__ == '__main__':
    print(json.dumps(check_sources(), indent=2))
