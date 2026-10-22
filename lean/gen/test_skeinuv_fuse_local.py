"""Exact grouped-vs-direct fuse_local checks using the production function body."""
import ast
import hashlib
import importlib.util
import json
import sys
from pathlib import Path
from sage.all import QQ

ROOT = Path(__file__).resolve().parents[2]
RUNTIME = ROOT/'twobridge/symbolic_fusion_runtime'
spec = importlib.util.spec_from_file_location('generic', RUNTIME/'generic.py')
g = importlib.util.module_from_spec(spec)
sys.modules['generic'] = g
spec.loader.exec_module(g)
source = RUNTIME/'resident.py'
node = next(n for n in ast.parse(source.read_text()).body
            if isinstance(n, ast.FunctionDef) and n.name == 'fuse_local')
namespace = {'G': g}
exec(compile(ast.Module(body=[node], type_ignores=[]), str(source), 'exec'), namespace)


def direct(colors, values, p, n):
    # Process the full state dictionary at every stage, without grouping or
    # extracting/reassembling a local tuple. Indices are global throughout.
    result = dict(values)
    for stage in range(n-1):
        output = {}
        index = p-1+stage
        for state, value in result.items():
            u = colors[0] if p == 1 else state[p-2]
            previous = colors[p] if stage == 0 else state[index-1]
            following = colors[p+stage+1]
            terminal = state[index+1]
            for e in g.intersect(previous, following, u, terminal):
                coefficient = g.recouple(u, previous, state[index], following, terminal, e)
                target = state[:index]+(e,)+state[index+1:]
                output[target] = output.get(target, g.F(0)) + value*coefficient
        result = {state: value for state, value in output.items() if value}
    return result


def source_states(colors):
    current = [((), colors[0])]
    for color in colors[1:-1]:
        current = [(state+(target,), target) for state, previous in current
                   for target in g.channels(previous, color)]
    return [state+(g.bb+g.bb,) for state, previous in current
            if g.admissible(previous, colors[-1], g.bb+g.bb)]

calls = set()
original_recouple = g.recouple

def traced_recouple(*args):
    calls.add(args)
    return original_recouple(*args)

g.recouple = traced_recouple
checks = []
for width in [4, 6]:
    colors = (g.aa,)+(g.label(1),)*(width-2)+(g.aa,)
    states = source_states(colors)
    for p,n in [(1,1),(1,2),(1,width-2),(2,2)]+([(2,3),(3,2)] if width==6 else []):
        if p+n > width-1: continue
        for mode in ['weighted', 'reversed', 'zero']:
            rows = list(enumerate(states))
            if mode == 'reversed': rows.reverse()
            values = {state: g.F(0) if mode == 'zero' else g.F((-1)**i*(i+1))
                      for i,state in rows}
            original = dict(values)
            actual = namespace['fuse_local'](colors, values, p, n)
            expected = direct(colors, values, p, n)
            # The source assumes stored frontiers contain only nonzero values.
            actual = {s:v for s,v in actual.items() if v}
            expected = {s:v for s,v in expected.items() if v}
            assert actual == expected, (width,p,n,mode)
            assert values == original
            assert all(len(s)==width-1 for s in actual)
            for state in actual:
                assert state[:p-1] in {s[:p-1] for s in values}
                assert state[p+n-2:] in {s[p+n-2:] for s in values}
            checks.append({'width':width,'p':p,'n':n,'mode':mode,
                           'source_states':len(values),'target_states':len(actual)})
    assert namespace['fuse_local'](colors, {}, 1, 2) == {}
    checks.append({'width':width,'case':'empty_frontier'})

# Independent factorial-sum check of every coefficient encountered above.
# The operands remain genuinely affine until the final specialization.
from functools import lru_cache
A = QQ(2)

def qint(n): return (A**(2*n)-A**(-2*n))/(A**2-A**-2)

@lru_cache(None)
def factorial(n):
    assert n >= 0
    result = QQ(1)
    for k in range(1,n+1): result *= qint(k)
    return result

def theta(a,b,c):
    m,n,p = (a+b-c)//2,(b+c-a)//2,(a+c-b)//2
    return (-1)**(m+n+p)*factorial(m+n+p+1)*factorial(m)*factorial(n)*factorial(p)/(factorial(m+n)*factorial(n+p)*factorial(m+p))

def scalar(a,b,i,c,d,j):
    low=[(a+b+i)//2,(d+c+i)//2,(a+d+j)//2,(c+b+j)//2]
    high=[(d+b+i+j)//2,(a+c+i+j)//2,(a+d+c+b)//2]
    pref=QQ(1)
    for h in high:
        for l in low: pref *= factorial(h-l)
    for v in (a,d,i,c,b,j): pref /= factorial(v)
    total=QQ(0)
    for k in range(max(low),min(high)+1):
        term=(-1)**k*factorial(k+1)
        for l in low: term /= factorial(k-l)
        for h in high: term /= factorial(h-k)
        total += term
    return pref*total*((-1)**j*qint(j+1))/(theta(a,d,j)*theta(b,c,j))

scalar_checks = 0
for args in sorted(calls):
    value=original_recouple(*args)
    for av,bv in ((10,3),(12,4)):
        integers=[l[0]*av+l[1]*bv+l[2] for l in args]
        assert QQ(value(A=A,u=A**av,v=A**bv)) == scalar(*integers), args
        scalar_checks += 1

paths=[source,RUNTIME/'generic.py',Path(__file__).resolve()]
record={'status':'passed','count':len(checks),'checks':checks,'scalar_checks':scalar_checks,
        'sources':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
        'assurance':'Exact symbolic algorithm comparisons plus independent factorial-sum checks of encountered coefficients at two specializations; not a universal Python execution proof.'}
(ROOT/'lean/validation/skeinuv-fuse-local-sage-2026-10-20.json').write_text(json.dumps(record,indent=2)+'\n')
print('SAGE_FUSE_LOCAL_PASS',len(checks),'algorithm cases;',scalar_checks,'independent scalar comparisons')
