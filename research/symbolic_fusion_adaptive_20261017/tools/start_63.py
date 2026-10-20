"""Run only after the stopped checkpoint handoff succeeds."""
import json,subprocess,os,time
from pathlib import Path
CODE=Path(__file__).resolve().parents[1];ROOT=CODE.parents[1]
import sys
sys.path.insert(0,str(CODE))
from checkpoints import atomic,canonical

def start(run):
 run=Path(run).resolve()
 if not (run/'migration.json').is_file():raise ValueError('missing verified migration')
 command=['sage','-python',str(CODE/'optimized.py'),'--design',str(run/'design.json'),'--out',str(run),'--workers','2','--reserve-gib','2','--memory-gib','18','--half-first']
 with (run/'run.log').open('xb') as log:
  proc=subprocess.Popen(command,cwd=ROOT,stdout=log,stderr=subprocess.STDOUT,start_new_session=True,env={**os.environ,'OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1'})
 record={'pid':proc.pid,'started_unix':time.time(),'run_directory':str(run),'command':command,'maximum_workers':2,'adaptive':True,'reserve_gib':2,'source_preserved':True,'AWS_used':False}
 atomic(run/'launch.json',canonical(record));atomic(CODE/'latest_63_launch.json',canonical(record));atomic(ROOT/'research/active_63_run.json',canonical(record))
 print(json.dumps(record),flush=True)

if __name__=='__main__':start(sys.argv[1])
