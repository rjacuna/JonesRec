"""Source-pinned mixed-colour Morse compilation and right-half reversal checks."""
import ast
import hashlib
import importlib.util
import json
import sys
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
RUNTIME=ROOT/'twobridge/symbolic_fusion_runtime'
spec=importlib.util.spec_from_file_location('morse_generic',RUNTIME/'generic.py')
g=importlib.util.module_from_spec(spec);sys.modules[spec.name]=g;spec.loader.exec_module(g)
node=next(n for n in ast.parse((RUNTIME/'kernels.py').read_text()).body if isinstance(n,ast.FunctionDef) and n.name=='next_colors')
ns={'label':g.label}
exec(compile(ast.Module(body=[node],type_ignores=[]),str(RUNTIME/'kernels.py'),'exec'),ns)


def step(colors,event,reverse=False):
    kind,p,*rest=event
    if reverse:kind={'cup':'cap','cap':'cup'}.get(kind,kind)
    total=sum(colors);offset=sum(colors[:p])
    if kind=='cup':
        if not 0<=p<=len(colors):raise ValueError('cup position')
        return colors[:p]+[1,1]+colors[p:],('cup',total,offset)
    if kind=='cap':
        if not 0<=p or colors[p:p+2]!=[1,1]:raise ValueError('cap boundary')
        return colors[:p]+colors[p+2:],('cap',total-2,offset)
    if kind=='crossing':
        if not 1<=p<len(colors) or rest[0] not in (-1,1):raise ValueError('crossing')
        a,b=colors[p-1:p+1]
        return colors[:p-1]+[b,a]+colors[p+1:],('crossing',total,sum(colors[:p-1]),a,b,rest[0])
    raise ValueError('marker is not an ordinary event')


def mirror(op):
    if op[0]=='cup':return ('cap',*op[1:])
    if op[0]=='cap':return ('cup',*op[1:])
    return (*op[:3],op[4],op[3],op[5])

checks=[];event_checks=0;sources=[RUNTIME/'generic.py',RUNTIME/'kernels.py',ROOT/'twobridge/punctured_fusion.py',Path(__file__).resolve()]
for path in sorted((ROOT/'twobridge/data/symbolic_fusion').glob('*.json')):
    data=json.loads(path.read_text())
    if 'designs' not in data:continue
    sources.append(path)
    for side,design in data['designs'].items():
        events=design['diagram']['instructions'];cuts=[i for i,e in enumerate(events) if e[0]=='block_loop']
        assert len(cuts)==1
        cut=cuts[0];p,n=events[cut][1:]
        for a in (0,4,9):
            colors=[a,a];trace=[];at_cut=None
            for i,event in enumerate(events):
                if event[0]=='block_loop':
                    assert 1<=p and 1<=n and p+n<=len(colors)
                    at_cut=colors.copy();continue
                updated,op=step(colors,event)
                source=[int(c.constant()) for c in ns['next_colors'](tuple(map(g.label,colors)),event)]
                assert updated==source
                trace.append((i,op));colors=updated;event_checks+=1
            assert colors==[a,a]
            backwards=[a,a];right=[]
            for event in reversed(events[cut+1:]):
                updated,op=step(backwards,event,True)
                source=[int(c.constant()) for c in ns['next_colors'](tuple(map(g.label,backwards)),event,True)]
                assert updated==source
                backwards=updated;right.append(op);event_checks+=1
            assert backwards==at_cut
            suffix=[op for i,op in trace if i>cut]
            assert right==[mirror(op) for op in reversed(suffix)]
            checks.append({'file':str(path.relative_to(ROOT)),'side':side,'a':a,'left_events':cut,'right_events':len(right),'boundary':at_cut,'block':[p,n]})

rejected=0
for colors,event in [([2,2],['cup',3]),([2,2],['cap',0]),([1],['cap',0]),([2,2],['crossing',0,1]),([2,2],['crossing',2,1]),([2,2],['crossing',1,0]),([2,2],['block_loop',1,1])]:
    try:step(colors,event)
    except ValueError:rejected+=1
    else:raise AssertionError((colors,event))
record={'status':'passed','diagram_checks':len(checks),'event_checks':event_checks,'rejections':rejected,'checks':checks,
        'sources':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
        'scope':'Exact catalog event-boundary and native-operation reversal correspondence. Does not prove rational-curve isotopy, sparse TL coefficient correctness, or marked enhancement moves.'}
(ROOT/'lean/validation/skeinuv-morse-compiler-sage-2026-10-20.json').write_text(json.dumps(record,indent=2)+'\n')
print('SAGE_MORSE_COMPILER_PASS',len(checks),'diagram specializations;',event_checks,'events;',rejected,'rejections')
