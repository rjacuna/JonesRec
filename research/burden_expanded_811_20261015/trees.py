import gzip,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import tree_audit as T
import structural_burden as B
H=Path(__file__).resolve().parent;old=json.loads(gzip.decompress((ROOT/'research/burden_62_811_20261015/8_11_refined.json.gz').read_bytes()));rows=[]
for name in ['left','right','U','V']:
 row=next(x for x in old['records'] if x['diagram']==name and x['core_power']==0)
 for method in ['greedy','balanced','product']:
  t=time.perf_counter();r={'diagram':name,'core_power':0,'method':method,'slot_cap':200000,'work_cap':20000000}
  try:p,s=T.audit(row['selected_spec'],method,cap=200000,work_cap=20000000);r.update(stats=s,polynomial=B.U.encode(p))
  except RuntimeError as e:r['excluded']=str(e)
  r['seconds']=time.perf_counter()-t;rows.append(r);(H/'trees.json').write_text(json.dumps(rows,indent=2)+'\n');print(name,method,r.get('stats',r.get('excluded')),round(r['seconds'],2),flush=True)
print('COMPLETE',flush=True)
