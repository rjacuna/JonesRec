"""Bounded upper-worker check using the same fresh, exact 6_2 workflow."""
import sys,time
from pathlib import Path
P=Path(__file__).resolve().parents[1];sys.path.insert(0,str(P))
import validate_workflows as V
from checkpoints import atomic,canonical
original=V.prepare
V.prepare=lambda knot,out,planned=False:original(knot,out,planned=True)
out=P/('upper_workers_'+str(time.time_ns()));out.mkdir();reports=[]
for n in (16,8):
    reports.append(V.trial('6_2',out,'fuse'+str(n),['--workers',str(n)],max_seconds=40,launcher='optimized.py'))
    atomic(out/'summary.json',canonical(reports))
print('RESULTS '+str(out),flush=True)
