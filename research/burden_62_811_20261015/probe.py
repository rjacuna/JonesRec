import gzip,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import structural_burden as B
H=Path(__file__).resolve().parent
for name,path in [('6_2','narrow_62_20261015/presentation_family.json.gz'),('8_11','narrow_811_20261015/selected_family.json.gz')]:
 d=json.loads(gzip.decompress((H.parent/path).read_bytes()));rows=d['families']['7']['records'] if name=='6_2' else d['records'];out=[]
 for r in rows:
  t=time.perf_counter();entry={'diagram':r['diagram'],'core_power':r['core_power']}
  try:
   p,s=B.audit(r['spec'],max_slots=200000,max_updates=20000000);entry.update(stats=s,polynomial=B.U.encode(p))
  except RuntimeError as e:entry['budget_exceeded']=str(e)
  entry['seconds']=time.perf_counter()-t;out.append(entry);(H/(name+'_probe.json')).write_text(json.dumps(out));print(name,entry['diagram'],entry['core_power'],entry.get('budget_exceeded',entry.get('stats',{}).get('scalar_updates')),round(entry['seconds'],2),flush=True)
