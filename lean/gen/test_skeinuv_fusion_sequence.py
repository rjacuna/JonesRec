"""Production fuse_local vs recursive native-context schedule and tree grafts."""
import ast
import hashlib
import importlib.util
import json
import sys
from pathlib import Path
from sage.all import QQ

ROOT=Path(__file__).resolve().parents[2]
RUNTIME=ROOT/'twobridge/symbolic_fusion_runtime'
spec=importlib.util.spec_from_file_location('generic',RUNTIME/'generic.py')
g=importlib.util.module_from_spec(spec);sys.modules['generic']=g;spec.loader.exec_module(g)
source=RUNTIME/'resident.py'
node=next(n for n in ast.parse(source.read_text()).body if isinstance(n,ast.FunctionDef) and n.name=='fuse_local')
namespace={'G':g}
exec(compile(ast.Module(body=[node],type_ignores=[]),str(source),'exec'),namespace)


def leaf(c): return ('leaf',c)
def join(z,l,r): return ('join',z,l,r)
def leaves(t): return (t[1],) if t[0]=='leaf' else leaves(t[2])+leaves(t[3])
def comb(tree,edges):
    for c,z in edges: tree=join(z,tree,leaf(c))
    return tree

def native_rows(u,b,y,steps,P,B,suffix,all_colors,path=()):
    # At each step the complete context is the prefix P, already-fused B,
    # all remaining original vertices, and the exterior suffix.
    if not steps:
        yield path,g.F(1),comb(join(y,P,B),suffix)
        return
    (c,z),*rest=steps
    original=comb(join(z,join(y,P,B),leaf(c)),rest+suffix)
    assert leaves(original)==all_colors
    for e in g.intersect(b,c,u,z):
        weight=g.recouple(u,b,y,c,z,e)
        if not weight: continue
        graft=join(e,B,leaf(c))
        rotated=comb(join(z,P,graft),rest+suffix)
        assert leaves(rotated)==all_colors
        for tail,value,tree in native_rows(u,e,z,rest,P,graft,suffix,all_colors,path+(e,)):
            yield tail,weight*value,tree


def states_for(colors):
    frontier=[((),colors[0])]
    for c in colors[1:-1]:
        frontier=[(s+(z,),z) for s,b in frontier for z in g.channels(b,c)]
    terminal=g.bb+g.bb if any(c[:2]!=(0,0) for c in colors) else g.label(2)
    return [s+(terminal,) for s,b in frontier if g.admissible(b,colors[-1],terminal)]

checks=[];tree_checks=0;collisions=0
for colors in [(g.aa,)+(g.label(1),)*(n-2)+(g.aa,) for n in (4,6,8)]+[(g.label(2),)*5]:
    states=states_for(colors)
    for p in range(1,len(colors)-1):
        for n in range(1,len(colors)-p+1):
            values={s:g.F((-1)**i*(i+1)) for i,s in enumerate(states)}
            if not values:continue
            expected={}
            for state,v in values.items():
                before=state[:p-1];after=state[p+n-2:]
                assert after
                u=before[-1] if before else colors[0]
                y=state[p-1]
                P=comb(leaf(colors[0]),list(zip(colors[1:p],before)))
                steps=list(zip(colors[p+1:p+n],state[p:p+n-1]))
                suffix=list(zip(colors[p+n:],state[p+n-1:]))
                assert len(steps)==n-1
                initial=comb(join(y,P,leaf(colors[p])),steps+suffix)
                assert initial==comb(leaf(colors[0]),list(zip(colors[1:],state)))
                for inner,weight,tree in native_rows(u,colors[p],y,steps,P,leaf(colors[p]),suffix,tuple(colors)):
                    target=before+inner+after
                    fused=comb(join(after[0],P,comb(leaf(colors[p]),list(zip(colors[p+1:p+n],inner)))),suffix)
                    assert tree==fused
                    assert len(target)==len(state)
                    if target in expected:collisions+=1
                    expected[target]=expected.get(target,g.F(0))+v*weight
                    tree_checks+=1
            expected={s:v for s,v in expected.items() if v}
            actual=namespace['fuse_local'](colors,values,p,n)
            assert actual==expected,(colors,p,n)
            checks.append({'colors':[list(c) for c in colors],'p':p,'n':n,'sources':len(values),'targets':len(actual)})
record={'status':'passed','cases':len(checks),'tree_context_checks':tree_checks,
        'accumulated_collisions':collisions,'checks':checks,
        'sources':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
                   for p in (source,RUNTIME/'generic.py',Path(__file__).resolve())},
        'assurance':'Exact source-function comparisons against recursive staged expansion and explicit tree grafts, including genuine affine labels. Native TL equality is proved separately in Lean; these tests do not prove Python interpreter correctness.'}
(ROOT/'lean/validation/skeinuv-fusion-sequence-sage-2026-10-20.json').write_text(json.dumps(record,indent=2)+'\n')
print('SAGE_FUSION_SEQUENCE_PASS',len(checks),'cases;',tree_checks,'tree contexts;',collisions,'collisions')
