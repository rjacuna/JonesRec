"""Fresh-process, uninstrumented production-engine family timing."""
import gzip,json,sys,time,resource
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import longitude_laurent_engine as engine
import u_laurent_engine as U
from parallel_backend import parallel
from computation_resources import resources,Resources
from skein_store import digest
name,which,trial=sys.argv[1:];H=Path(__file__).resolve().parent
receipt=json.loads(gzip.decompress((H/name/'receipt.json.gz').read_bytes()))
assert which in ('baseline','selected')
rows=[]
with parallel(1),resources(Resources()):
 start=time.perf_counter()
 for row in receipt['records']:
  t=time.perf_counter();answer,stats=engine.evaluate(row[which+'_spec'],store=None,merge_meridians=True)
  assert U.encode(answer)==row['merged_polynomial']
  rows.append({'diagram':row['diagram'],'core_power':row['core_power'],'seconds':time.perf_counter()-t,'polynomial_sha256':digest(U.encode(answer))})
 elapsed=time.perf_counter()-start
result={'knot':name,'plan':which,'trial':int(trial),'receipt_sha256':digest(receipt),'engine_version':engine.VERSION,'family_seconds':elapsed,'peak_process_rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'records':rows,'instrumented':False,'fresh_process':True,'private_no_store_evaluation':True,'all_outputs_equal':True}
path=H/name/f'benchmark_{which}_{trial}.json';assert not path.exists();path.write_text(json.dumps(result,indent=2)+'\n')
print(name,which,trial,elapsed,flush=True)
