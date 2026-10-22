"""Exact small comparisons between serial and emitted-transition kernels."""
import ast,hashlib,importlib.util,json,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];base=ROOT/'twobridge/symbolic_fusion_runtime'
p=base/'generic.py';spec=importlib.util.spec_from_file_location('g',p);g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
raw=(base/'kernels.py').read_text();tree=ast.parse(raw)
functions=[x for x in tree.body if isinstance(x,ast.FunctionDef) and x.name in ('transitions','next_colors')]
ns={'G':g,'F':g.F,'L':g.L,'ZERO':g.ZERO,'label':g.label}
exec(compile(ast.Module(body=functions,type_ignores=[]),str(base/'kernels.py'),'exec'),ns)

def emitted(colors,values,event,reverse=False):
 out={}
 for s,v in values.items():
  for target,co in ns['transitions'](colors,s,event,reverse):out[target]=out.get(target,g.F(0))+v*co
 return ns['next_colors'](colors,event,reverse),{s:v for s,v in out.items() if v}
one=g.label(1);two=g.label(2);z=g.ZERO
base_colors=(one,one);base_values={(z,):g.F(2),(two,):g.F(3)}
checks=[]
for event in [('crossing',1,1),('crossing',1,-1),('cup',0),('cup',1)]:
 expected=g.serial_step(base_colors,base_values,event)
 assert emitted(base_colors,base_values,event)==expected
 checks.append(str(event))
 if event[0]=='cup':
  colors,values=expected
  cap=('cap',event[1]);assert emitted(colors,values,cap)==g.serial_step(colors,values,cap)
  checks.append(str(cap))
  rev=('cup',event[1]);assert emitted(colors,values,rev,True)==g.serial_step(colors,values,rev,True)
  checks.append('reverse '+str(rev))
colors,values=g.serial_step(base_colors,base_values,('cup',1))
for sign in (1,-1):
 event=('crossing',2,sign);assert emitted(colors,values,event)==g.serial_step(colors,values,event);checks.append(str(event))
# The tensor unit may be reopened after an accepted cap closes every strand.
colors=();values={():g.F(1)}
for event in [('cup',0),('cap',0),('cup',0)]:
 expected=g.serial_step(colors,values,event)
 assert emitted(colors,values,event)==expected
 checks.append('empty-boundary '+str(event))
 colors,values=expected
# Module reduction must use distinct degree rows and reject missing ones.
import sys
sys.path.insert(0,str(ROOT/'twobridge'))
from quantum_longitude import SlideReducer,Y,y,t
r=SlideReducer(2,{2:y**2-y-t,3:y**3-2*y-3*t})
assert r.reduce(y**3)==2*y+3*t
assert r.reduce(y*(y**2-y-t))!=0
try:r.reduce(y**4)
except ValueError as e:assert 'missing' in str(e)
else:raise AssertionError('missing independent slide row accepted')
result={'date':'2026-10-20','time':time.time(),'checks':checks,'slide_checks':3,'source_hashes':{str(q.relative_to(ROOT)):hashlib.sha256(q.read_bytes()).hexdigest() for q in [p,base/'kernels.py',ROOT/'twobridge/quantum_longitude.py']},'status':'passed','scope':'Finite exact implementation comparisons; not a universal Python proof or 8_11 geometry certificate.'}
(ROOT/'lean/validation/skeinuv-sage-transitions-2026-10-20.json').write_text(json.dumps(result,indent=2)+'\n')
print('TRANSITION_AND_SLIDE_CORRESPONDENCE_PASS',len(checks)+3,'checks')
