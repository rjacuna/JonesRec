"""Fail-fast alternate contraction pilot for the blocked zero-core U/V inputs."""
import gzip,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import fast_tree_audit as T
import structural_burden as B
H=Path(__file__).resolve().parent;source=json.loads(gzip.decompress((ROOT/'research/burden_62_811_20261015/6_2_refined.json.gz').read_bytes()));rows=[]
for name in ['U','V']:
 row=next(x for x in source['records'] if x['diagram']==name and x['core_power']==0)
 for method in ['greedy','window','window12']:
  t=time.perf_counter();entry={'diagram':name,'core_power':0,'method':method,'slot_cap':200000,'work_cap':20000000}
  try:p,s=T.audit(row['selected_spec'],method,cap=200000,work_cap=20000000);entry.update(stats=s,polynomial=B.U.encode(p))
  except RuntimeError as error:entry['excluded']=str(error)
  entry['seconds']=time.perf_counter()-t;rows.append(entry);(H/'tree_pilot.json').write_text(json.dumps(rows,indent=2)+'\n');print(name,method,entry.get('stats',entry.get('excluded')),round(entry['seconds'],2),flush=True)
print('COMPLETE',flush=True)
