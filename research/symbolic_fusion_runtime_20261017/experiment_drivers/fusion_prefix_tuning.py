import sys,time,json
from pathlib import Path
p=Path('/Users/drakezhard/Projects/JonesRec/research/symbolic_fusion_runtime_20261017');sys.path.insert(0,str(p))
import validate_workflows as V
from checkpoints import atomic,canonical
out=p/('prefix_'+str(time.time_ns()));out.mkdir();results=[]
for knot in ('5_2','6_1'):
 results.append(V.trial(knot,out,'prefix',['--reuse-prefixes']))
prepare=V.prepare
for name,options,planned in [('prefix',['--reuse-prefixes'],False),('planned_prefix',['--reuse-prefixes'],True),('planned_prefix_fuse2',['--reuse-prefixes','--transport','native','--no-task-cache','--parallel-stage','fuse','--workers','2','--threshold','128'],True),('planned_prefix_fuse4',['--reuse-prefixes','--transport','native','--no-task-cache','--parallel-stage','fuse','--workers','4','--threshold','128'],True)]:
 def selected(knot,path,planned_unused=False,**kw):return prepare(knot,path,planned=planned)
 V.prepare=selected
 results.append(V.trial('6_2',out,name,options,max_seconds=50));atomic(out/'summary.json',canonical(results))
V.prepare=prepare
winner=min((r for r in results if r['knot']=='6_2' and r.get('exact_matrices_equal')),key=lambda r:r['total_seconds'])
atomic(out/'best.json',canonical(winner));print('RESULTS '+str(out),flush=True)
