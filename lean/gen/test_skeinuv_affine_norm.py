"""Exact affine Rat and fused_norm specialization checks; no runtime orchestration."""
import ast
import hashlib
import importlib.util
import json
import sys
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
from sage.all import QQ

ROOT = Path(__file__).resolve().parents[2]
RUNTIME = ROOT/'twobridge/symbolic_fusion_runtime'
spec = importlib.util.spec_from_file_location('generic', RUNTIME/'generic.py')
g = importlib.util.module_from_spec(spec)
sys.modules['generic'] = g
spec.loader.exec_module(g)
source = RUNTIME/'run.py'
node = next(n for n in ast.parse(source.read_text()).body
            if isinstance(n, ast.FunctionDef) and n.name == 'fused_norm')

class TracedRat(g.Rat):
    last = None
    def value(self):
        TracedRat.last = self
        return super().value()

namespace = {name: getattr(g, name) for name in ('theta', 'delta', 'aa', 'bb')}
namespace['Rat'] = TracedRat
exec(compile(ast.Module(body=[node], type_ignores=[]), str(source), 'exec'), namespace)
A = QQ(2)

def ev(l, a, b):
    return l[0]*a+l[1]*b+l[2]

def qi(n):
    return (A**(2*n)-A**(-2*n))/(A**2-A**-2)

@lru_cache(None)
def fact(n):
    assert n >= 0
    result = QQ(1)
    for j in range(1, n+1): result *= qi(j)
    return result

def theta(a, b, c):
    assert (a+b+c)%2 == 0 and abs(a-b) <= c <= a+b
    m, n, p = (a+b-c)//2, (b+c-a)//2, (a+c-b)//2
    return (-1)**(m+n+p)*fact(m+n+p+1)*fact(m)*fact(n)*fact(p)/(fact(m+n)*fact(n+p)*fact(m+p))

def delta(n): return (-1)**n*qi(n+1)

def raw_specialization(r, a, b):
    result = QQ(-1)**ev(r.parity, a, b)
    for l, exponent in r.facts.items():
        if exponent: result *= fact(ev(l,a,b))**exponent
    return result

def check_guards(r):
    assert r.parity[0]%2 == r.parity[1]%2 == 0
    groups = defaultdict(list)
    for label, exponent in r.facts.items():
        if exponent: groups[label[:2]].append((label[2], exponent))
    for key, rows in groups.items():
        if key != (0,0): assert sum(e for _,e in rows) == 0
    return {str(key): min(c for c,_ in rows) for key,rows in groups.items()}

def comb(items):
    result = items[0]
    for item in items[1:]: result = (result,item)
    return result

def labellings(shape, root=False):
    if isinstance(shape, g.L): return [(shape,None,None)]
    result = []
    for left in labellings(shape[0]):
        for right in labellings(shape[1]):
            totals = [g.bb+g.bb] if root else g.channels(left[0],right[0])
            for z in totals:
                if g.admissible(left[0],right[0],z): result.append((z,left,right))
    return result

def channels(tree):
    z,l,r = tree
    return [] if l is None else channels(l)+channels(r)+[z]

def gram(tree,a,b):
    z,l,r = tree
    if l is None: return QQ(1)
    return gram(l,a,b)*gram(r,a,b)*theta(ev(l[0],a,b),ev(r[0],a,b),ev(z,a,b))/delta(ev(z,a,b))

checks = []
for length,p,n in [(4,1,2),(6,1,2),(6,2,2),(6,1,4),(6,3,2)]:
    colors = [g.aa]+[g.label(1)]*(length-2)+[g.aa]
    shape = comb([comb(colors[:p]),comb(colors[p:p+n]),*colors[p+n:]])
    trees = labellings(shape, root=True)
    for index in sorted({0,len(trees)//2,len(trees)-1}):
        tree=trees[index]; state=channels(tree)
        symbolic=namespace['fused_norm'](tuple(colors),tuple(state),p,n)
        r=TracedRat.last
        minima=check_guards(r)
        for a,b in [(10,3),(12,4),(14,5)]:
            actual=QQ(symbolic(A=A,u=A**a,v=A**b))
            raw=raw_specialization(r,a,b)
            expected=gram(tree,a,b)*delta(2*b)/theta(a,a,2*b)
            assert actual == raw == expected, (length,p,n,index,a,b)
            checks.append({'length':length,'p':p,'n':n,'state':[list(l) for l in state],
                           'a':a,'b':b,'group_minima':minima,'value':str(actual)})

# Multiple coefficient groups, negative offsets, and zero Counter entries.
for a,b in [(10,3),(12,4),(14,5)]:
    r=g.Rat().fact(g.L(2,0,-3),-1).fact(g.L(2,0,1))
    r.fact(g.L(0,2,-3),-2).fact(g.L(0,2,2),2).fact(3).fact(4).fact(4,-1)
    r.parity=g.L(2,4,-1)
    check_guards(r)
    assert QQ(r.value()(A=A,u=A**a,v=A**b)) == raw_specialization(r,a,b)
    checks.append({'case':'mixed_negative_offsets_and_cancelled_entries','a':a,'b':b})

for label in [g.L(1,0,0), g.L(0,2,-1)]:
    try: g.Rat().fact(label).value()
    except ValueError as error: assert 'uncancelled generic factorial' in str(error)
    else: raise AssertionError('unbalanced group accepted')
for parity in [g.L(1,0,0),g.L(0,1,0)]:
    r=g.Rat();r.parity=parity
    try:r.value()
    except ValueError as error: assert 'uncancelled generic parity' in str(error)
    else:raise AssertionError('invalid parity accepted')

paths=[source,RUNTIME/'generic.py',Path(__file__).resolve()]
record={'status':'passed','exact_checks':len(checks),'rejection_checks':4,'checks':checks,
        'sources':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
        'assurance':'Actual affine aa/bb inputs remain symbolic until evaluation. Finite exact checks support, but do not replace, the general Lean specialization theorem or verify Python execution.'}
(ROOT/'lean/validation/skeinuv-affine-norm-sage-2026-10-20.json').write_text(json.dumps(record,indent=2)+'\n')
print('SAGE_AFFINE_NORM_PASS',len(checks),'exact checks; 4 rejection checks')
