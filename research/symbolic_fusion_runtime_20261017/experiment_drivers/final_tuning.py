"""Fresh 6_2 worker-count comparison; no baseline rerun or 6_3 evaluation."""
import sys,time
from pathlib import Path
P=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(P))
import validate_workflows as V
from checkpoints import atomic,canonical
out=P/('final_tuning_'+str(time.time_ns()));out.mkdir();original=V.prepare

def prepare(knot,path,planned=False):return original(knot,path,planned=knot=='6_2')
V.prepare=prepare
reports=[]
for knot in ('5_2','6_1'):
    reports.append(V.trial(knot,out,'optimized_default',[],launcher='optimized.py'))
for n in (8,4,2):
    options=['--workers',str(n)]
    reports.append(V.trial('6_2',out,'planned_prefix_fuse'+str(n),options,max_seconds=45,launcher='optimized.py'))
    atomic(out/'summary.json',canonical(reports))
print('RESULTS '+str(out),flush=True)
