"""Compare failed 20M tree pilots against now-known native slide costs."""
import gzip,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import structural_burden as B
import tree_audit as T
import tree_planner as P
H=Path(__file__).resolve().parent;old=json.loads(gzip.decompress((ROOT/'research/burden_62_811_20261015/8_11_refined.json.gz').read_bytes()));r=json.loads(gzip.decompress((H/'small_results.json.gz').read_bytes()));rows=[]
for native in r['records']:
 if 'failed' in native:continue
 name=native['diagram'];source=next(x for x in old['records'] if x['diagram']==name and x['core_power']==0);seen={}
 for method in ['greedy','balanced']:
  plan=P.plan(source['selected_spec'],method);key=B.digest(plan);t=time.perf_counter();entry={'diagram':name,'method':method,'plan_sha256':key,'slot_cap':200000,'work_cap':native['selected_stats']['scalar_updates']}
  if key in seen:entry.update(reused_identical_plan=seen[key]['method'],excluded=seen[key].get('excluded'),stats=seen[key].get('stats'))
  else:
   try:p,s=T.audit(source['selected_spec'],method,cap=200000,work_cap=entry['work_cap']);assert B.U.encode(p)==native['polynomial'];entry.update(stats=s,polynomial=B.U.encode(p))
   except RuntimeError as error:entry['excluded']=str(error)
  entry['seconds']=time.perf_counter()-t;seen[key]=entry;rows.append(entry);(H/'tree_comparison.json').write_text(json.dumps(rows,indent=2)+'\n');print(name,method,entry.get('excluded',entry.get('stats')),entry.get('reused_identical_plan','new'),round(entry['seconds'],1),flush=True)
print('COMPLETE',flush=True)
