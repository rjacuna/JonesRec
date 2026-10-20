import sys,time
from pathlib import Path
p=Path('/Users/drakezhard/Projects/JonesRec/research/symbolic_fusion_adaptive_20261017');sys.path.insert(0,str(p))
import validate_workflows as V
from checkpoints import atomic,canonical
out=p/('validation_'+str(time.time_ns()));out.mkdir();results=[]
for knot in ('5_2','6_1'):
 results.append(V.trial(knot,out,'adaptive_two_workers',['--workers','2','--threshold','1','--half-first','--transport','native','--no-task-cache','--parallel-stage','fuse','--reuse-prefixes'],launcher='run.py'))
atomic(out/'verified.json',canonical(results));print('RESULTS '+str(out),flush=True)
