"""Same-budget forward-order controls for the completed reversed slides."""
import gzip,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import structural_burden as B
H=Path(__file__).resolve().parent;old=json.loads(gzip.decompress((ROOT/'research/burden_62_811_20261015/8_11_refined.json.gz').read_bytes()));out=[]
for name in ['left','right']:
 row=next(x for x in old['records'] if x['diagram']==name and x['core_power']==0);t=time.perf_counter();r={'diagram':name,'core_power':0,'slot_cap':2000000,'work_cap':75000000,'order':'previous forward prefix order'}
 try:p,s=B.audit(row['selected_spec'],max_slots=2000000,max_updates=75000000);r.update(stats=s,polynomial=B.U.encode(p))
 except RuntimeError as e:r['excluded']=str(e)
 r['seconds']=time.perf_counter()-t;out.append(r);(H/'baseline_orders.json').write_text(json.dumps(out,indent=2)+'\n');print(name,r.get('excluded',r.get('stats')),round(r['seconds'],1),flush=True)
print('COMPLETE',flush=True)
