import gzip,json,sys,time,statistics
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import longitude_laurent_engine as E
import coalesced_burden as F
import shared_polynomial_burden as S
from parallel_backend import parallel
from computation_resources import resources,Resources
H=Path(__file__).resolve().parent;r=json.loads(gzip.decompress((H/'slides.json.gz').read_bytes()));assert r['complete'];rows=[x for x in r['records'] if not x.get('failed')];expected=[E.decode(x['polynomial']) for x in rows];trials=[]
with parallel(1),resources(Resources()):
 for trial in range(5):
  names=['previous_native','selected_native','selected_coalesced','selected_shared'];names=names[trial%4:]+names[:trial%4]
  for name in names:
   start=time.perf_counter();values=[]
   for row in rows:
    spec=row['previous_spec'] if name=='previous_native' else row['selected_spec']
    if name in ['previous_native','selected_native']:value,_=E.evaluate(spec,store=None,merge_meridians=True)
    elif name=='selected_coalesced':value,_=F.audit(spec)
    else:value,_=S.audit(spec)
    values.append(value)
   elapsed=time.perf_counter()-start;assert values==expected;trials.append({'trial':trial,'mode':name,'seconds':elapsed});print(trial,name,round(elapsed,4),flush=True)
(H/'benchmark.json').write_text(json.dumps({'inputs':len(rows),'scope':'slides only','trials':trials,'median_seconds':{name:statistics.median(x['seconds'] for x in trials if x['mode']==name) for name in names},'warm_same_process':True,'prototype_counters_included':True,'annihilation_started':False},indent=2)+'\n');print('COMPLETE',flush=True)
