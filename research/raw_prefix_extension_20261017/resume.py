"""Resume the unchanged pinned evaluator after verified prefix installation."""
import json,os,subprocess,time
from pathlib import Path
root=Path(__file__).resolve().parents[2]
active=root/'research/active_63_run.json'
old=json.loads(active.read_text());run=Path(old['run_directory'])
receipt=json.loads((run/'prefix_extension_receipt.json').read_text())
if len(receipt['extensions'])!=2 or not receipt['all_payload_hashes_verified']:
    raise ValueError('missing two verified continuations')
try:os.kill(old['pid'],0)
except ProcessLookupError:pass
else:raise RuntimeError('old process still exists')
(root/'research/raw_prefix_extension_20261017/previous_launch.json').write_text(json.dumps(old,indent=2))
with (run/'run.log').open('ab') as log:
    log.write((json.dumps({'phase':'prefix_extension_resume','time':time.time(),'receipt':'prefix_extension_receipt.json'})+'\n').encode());log.flush()
    proc=subprocess.Popen(old['command'],cwd=root,stdout=log,stderr=subprocess.STDOUT,start_new_session=True,
        env={**os.environ,'OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1'})
new={**old,'pid':proc.pid,'started_unix':time.time(),'previous_pid':old['pid'],'prefix_extension':str(run/'prefix_extension_receipt.json')}
tmp=active.with_suffix('.tmp');tmp.write_text(json.dumps(new));os.replace(tmp,active)
(root/'research/raw_prefix_extension_20261017/resumed_launch.json').write_text(json.dumps(new,indent=2))
print(json.dumps(new),flush=True)
