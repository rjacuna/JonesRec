"""Wall-clock comparison; new prototypes include their counting overhead."""
import gzip,json,sys,time,statistics
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import longitude_laurent_engine as E
import coalesced_burden as F
import shared_polynomial_burden as S
from parallel_backend import parallel
from computation_resources import resources,Resources
H=Path(__file__).resolve().parent;r=json.loads(gzip.decompress((H/'final.json.gz').read_bytes()));rows=r['records'];expected=[E.decode(x['polynomial']) for x in rows];trials=[]
with parallel(1),resources(Resources()):
 for trial in range(7):
  names=['previous_native','selected_native','selected_coalesced','selected_shared'];names=names[trial%4:]+names[:trial%4]
  for name in names:
   start=time.perf_counter();values=[]
   for row in rows:
    spec=row['previous_spec'] if name=='previous_native' else row['selected_spec']
    if name in ['previous_native','selected_native']:value,_=E.evaluate(spec,store=None,merge_meridians=True)
    elif name=='selected_coalesced':value,_=F.audit(spec)
    else:value,_=S.audit(spec)
    values.append(value)
   elapsed=time.perf_counter()-start;assert values==expected
   trials.append({'trial':trial,'mode':name,'seconds':elapsed,'exact_equal':True});print(trial,name,round(elapsed,6),flush=True)
summary={'trials':trials,'median_seconds':{name:statistics.median(x['seconds'] for x in trials if x['mode']==name) for name in names},'same_process_warm_trials':True,'prototype_counters_included':True,'production_counter_instrumentation':False,'annihilation_started':False}
(H/'benchmark.json').write_text(json.dumps(summary,indent=2)+'\n');print('COMPLETE',summary['median_seconds'],flush=True)
