"""Single reversed-order scaling probes; no full family or matrix build."""
import copy,gzip,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import structural_burden as B
H=Path(__file__).resolve().parent;old=json.loads(gzip.decompress((ROOT/'research/burden_62_811_20261015/8_11_refined.json.gz').read_bytes()));base=json.loads(gzip.decompress((ROOT/'research/burden_62_811_20261015/8_11_envelope.json.gz').read_bytes()));rows=[]
for name in ['left','right']:
 for power in [1,25]:
  previous=next(x for x in old['records'] if x['diagram']==name and x['core_power']==power);source=next(x for x in base['records'] if x['diagram']==name and x['core_power']==power);spec=copy.deepcopy(previous['selected_spec']);spec['order'].reverse();t=time.perf_counter();r={'diagram':name,'core_power':power,'slot_cap':2000000,'work_cap':75000000,'order_operation':'reverse previous saved order','source_spec':source['source_spec'],'selected_spec':spec,'selected_moves':source['certificate']['moves']}
  try:p,s=B.audit(spec,max_slots=2000000,max_updates=75000000);r.update(stats=s,polynomial=B.U.encode(p));B.replay_moves(source['source_spec'],r['selected_moves'],spec)
  except RuntimeError as e:r['excluded']=str(e)
  r['seconds']=time.perf_counter()-t;rows.append(r);(H/'scaling.json.gz').write_bytes(gzip.compress(json.dumps({'complete':False,'records':rows,'annihilation_started':False}).encode(),mtime=0));print(name,power,r.get('excluded',r.get('stats',{}).get('scalar_updates')),round(r['seconds'],2),flush=True)
(H/'scaling.json.gz').write_bytes(gzip.compress(json.dumps({'complete':True,'records':rows,'annihilation_started':False}).encode(),mtime=0));print('COMPLETE',flush=True)
