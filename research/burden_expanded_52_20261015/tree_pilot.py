import gzip,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import tree_burden as T
import structural_burden as B
H=Path(__file__).resolve().parent
source=json.loads(gzip.decompress((ROOT/'research/burden_minimum_20261015/5_2/polished.json.gz').read_bytes()));rows=[]
for r in source['records']:
 for method in ['greedy','window','window12']:
  t=time.perf_counter();entry={'diagram':r['diagram'],'core_power':r['core_power'],'method':method,'sweep_work':r['selected_stats']['scalar_updates']}
  try:
   p,s=T.audit(r['selected_spec'],method,cap=source['slot_cap'],work_cap=r['selected_stats']['scalar_updates']);assert B.U.encode(p)==r['merged_polynomial'];entry.update(stats=s,exact_equal=True)
  except RuntimeError as error:entry['budget_exceeded']=str(error)
  entry['seconds']=time.perf_counter()-t;rows.append(entry);(H/'tree_pilot.json').write_text(json.dumps(rows,indent=2)+'\n');print(r['diagram'],r['core_power'],method,entry.get('stats',entry.get('budget_exceeded')),round(entry['seconds'],2),flush=True)
