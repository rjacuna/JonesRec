"""Run the replacement container; resume the original backup supervisor on exit."""
import subprocess,time,json,os,signal
from pathlib import Path
BASE=Path('/srv/jonesrec-symbolic/attempt2');ROOT=BASE.parent
deadline=json.loads((BASE/'run/computation_start.json').read_text())['deadline']
name='jonesrec-symbolic-811-resident-only'
try:
 command=['docker','run','--name',name,'--user','0','--cpus','32','--memory','232g','--memory-swap','397g','--pids-limit','8192','--network','none',
  '--mount',f'type=bind,src={BASE}/project,dst=/work,readonly','--mount',f'type=bind,src={ROOT},dst=/data','--workdir','/work',
  '-e','OPENBLAS_NUM_THREADS=1','-e','OMP_NUM_THREADS=1','-e','MKL_NUM_THREADS=1','-e','PYTHONDONTWRITEBYTECODE=1',
  '-e','FUSION_RESTORE_WORKERS=1','jonesrec-sage:prepared','-python','/data/attempt2/run/resident-only/only.py']
 with (BASE/'run/resident-only/run.log').open('ab',buffering=0) as log:
  process=subprocess.Popen(command,stdout=log,stderr=subprocess.STDOUT)
  try:code=process.wait(timeout=max(1,deadline-time.time()))
  except subprocess.TimeoutExpired:
   subprocess.run(['docker','kill',name],check=False,timeout=20);code=process.wait(timeout=20)
  (BASE/'run/resident-only/container_exit.json').write_text(json.dumps({'returncode':code,'unix':time.time(),'deadline':deadline}))
finally:
 subprocess.run(['docker','kill',name],capture_output=True,timeout=20)
 # Both old services were paused deliberately for this handoff. The supervisor
 # observes the old container exit, exports the whole run tree and verifies it.
 for pid in (3344,1830):
  try:os.kill(pid,signal.SIGCONT)
  except ProcessLookupError:pass
