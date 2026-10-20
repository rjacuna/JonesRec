"""Adopt the running right container without resetting its authorized budget."""
import subprocess,time,json,os,signal
from pathlib import Path
ROOT=Path('/srv/jonesrec-symbolic/attempt2/run');name='jonesrec-symbolic-811-resident-right'
e=json.loads((ROOT/'deadline_extension.json').read_text());deadline=e['new_deadline']
try:
 while time.time()<deadline:
  p=subprocess.run(['docker','inspect','-f','{{.State.Running}}',name],capture_output=True,text=True,timeout=20)
  if p.returncode or p.stdout.strip()!='true':break
  time.sleep(min(2,max(.1,deadline-time.time())))
finally:
 subprocess.run(['docker','kill',name],capture_output=True,timeout=30)
 for pid in (e['suspended_right_handoff_pid'],42768,3344,1830):
  try:os.kill(pid,signal.SIGCONT)
  except ProcessLookupError:pass
 (ROOT/'resident-right/extended_handoff_finished.json').write_text(json.dumps({'unix':time.time(),'deadline':deadline}))
