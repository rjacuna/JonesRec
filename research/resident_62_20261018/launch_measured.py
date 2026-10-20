"""Measure real cold subprocess wall time through the exact-verification barrier."""
import json,subprocess,time
from pathlib import Path
HERE=Path(__file__).resolve().parent
start=time.monotonic();cold=None
with (HERE/'benchmark_62_repeat.log').open('w') as log:
 p=subprocess.Popen(['sage','-python',str(HERE/'benchmark.py')],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,bufsize=1)
 for line in p.stdout:
  log.write(line);log.flush()
  try:d=json.loads(line)
  except ValueError:continue
  if d.get('cold_completed'):cold=time.monotonic()-start
  if d.get('complete') and 'resident_checkpoint_restore_including_startup_seconds' in d:
   result=d
 if p.wait()!=0:raise RuntimeError('benchmark failed; see log')
result['observed_cold_subprocess_wall_seconds_including_verification']=cold
result['observed_full_wall_including_checkpoint_recovery_test']=time.monotonic()-start
(HERE/'measured_repeat.json').write_text(json.dumps(result,indent=2));print(json.dumps(result),flush=True)
