"""Launch only the verified migrated 6_3 run, with two adaptive workers."""
import json,os,subprocess,time
from pathlib import Path
CODE=Path(__file__).resolve().parents[1];ROOT=CODE.parents[1]
run=CODE/'resume_63'
if not (run/'migration.json').is_file():raise ValueError('missing verified migration')
old=json.loads((ROOT/'research/active_63_run.json').read_text())
try:os.kill(old['pid'],0)
except ProcessLookupError:pass
else:raise RuntimeError('previous coordinator still alive')
command=['sage','-python',str(CODE/'optimized.py'),'--design',str(run/'design.json'),'--out',str(run),'--workers','2','--reserve-gib','2','--memory-gib','18','--half-first']
with (run/'run.log').open('xb') as log:
 proc=subprocess.Popen(command,cwd=ROOT,stdout=log,stderr=subprocess.STDOUT,start_new_session=True,env={**os.environ,'OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1'})
record={**old,'pid':proc.pid,'command':command,'run_directory':str(run),'started_unix':time.time(),
        'previous_pid':old['pid'],'previous_run_directory':old['run_directory'],'weight_workers':2,'weight_soft_reserve_gib':4,'weight_input_batch_mib':4}
(run/'launch.json').write_text(json.dumps(record,indent=2))
active=ROOT/'research/active_63_run.json';tmp=active.with_suffix('.tmp');tmp.write_text(json.dumps(record));os.replace(tmp,active)
print(json.dumps(record),flush=True)
