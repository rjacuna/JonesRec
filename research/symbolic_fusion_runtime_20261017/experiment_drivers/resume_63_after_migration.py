"""User-authorized local continuation after verified, storage-only migration."""
import sys,time,json,subprocess,os,hashlib
from pathlib import Path
import psutil
HERE=Path(__file__).resolve().parents[1];ROOT=HERE.parents[1]
sys.path.insert(0,str(HERE))
from checkpoints import atomic,canonical
import checkpoints as CP
source=HERE/'migration_63_1792212237509517000'
destination=HERE/('resume_63_'+str(time.time_ns()))
# No diagram work may begin before the full original frontier restores.
while not (source/'verified.json').exists():
    if CP.STOP:raise SystemExit(75)
    if not psutil.pid_exists(16366):raise RuntimeError('legacy migration ended without verification')
    time.sleep(3)
verified=json.loads((source/'verified.json').read_text())
if verified['rows_restored']!=214416 or verified['index']!=60 or not verified['complete_half'] or verified['diagram_events_executed']!=0:raise ValueError('migration validation failed')
for path in (HERE/'final_tuning_1792212380619841000/summary.json',HERE/'upper_workers_1792212480953426000/summary.json'):
    if not all(r.get('exact_matrices_equal') and r.get('exact_columns_equal') for r in json.loads(path.read_text())):raise ValueError('preflight matrices did not match')
from promote_migrated_store import promote
promote(source,destination)
command=['sage','-python',str(HERE/'optimized.py'),'--design',str(destination/'design.json'),'--out',str(destination),'--workers','4','--reserve-gib','4','--memory-gib','18','--half-first']
with (destination/'run.log').open('wb') as log:
    child=subprocess.Popen(command,cwd=ROOT,stdout=log,stderr=subprocess.STDOUT,start_new_session=True,env={**os.environ,'OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1'})
receipt={'pid':child.pid,'started_unix':time.time(),'command':command,'source_migration':str(source),'run_directory':str(destination),'AWS_used':False,'authorization':'Resume 6_3 after optimizing and verifying 5_2, 6_1 and 6_2','original_checkpoint_retained':True,'reserve_gib':4,'memory_ceiling_gib':18,'workers':4,'half_first':True}
atomic(destination/'launch.json',canonical(receipt));atomic(HERE/'latest_63_launch.json',canonical(receipt))
print('LAUNCHED '+str(destination),flush=True)
