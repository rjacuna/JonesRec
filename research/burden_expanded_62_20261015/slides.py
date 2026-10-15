"""Budgeted broad order search and exact kernel experiments on 6_2 slides."""
import copy,gzip,json,sys,time,math
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import structural_burden as B
import structural_envelope as C
import burden_block_search as K
import coalesced_burden as F
import shared_polynomial_burden as S
H=Path(__file__).resolve().parent;load=lambda p:json.loads(gzip.decompress(p.read_bytes()));old=load(ROOT/'research/burden_62_811_20261015/6_2_refined.json.gz');base=load(ROOT/'research/burden_62_811_20261015/6_2_envelope.json.gz');target=H/'slides.json.gz'
r=load(target) if target.exists() else {'records':[],'complete':False,'annihilation_started':False,'slot_cap':200000};completed={(x['diagram'],x['core_power']) for x in r['records']}
for row in old['records']:
 name,j=row['diagram'],row['core_power']
 if name not in ['left','right'] or (name,j) in completed:continue
 t=time.perf_counter();original=next(x for x in base['records'] if (x['diagram'],x['core_power'])==(name,j));previous=row['selected_spec'];path=row.get('selected_moves',original['certificate']['moves']);best=None;trials=[]
 try:
  pp,ps=B.audit(previous,max_slots=2000000,max_updates=20000000)
 except RuntimeError as error:pp=ps=None;previous_failure=str(error)
 if ps and ps['peak_live_monomial_slots']<=200000:best={'spec':previous,'stats':ps,'moves':path,'poly':pp}
 seeds=[('previous',previous,path),('original',original['source_spec'],[])];seen=set()
 for seed,spec,moves in seeds:
  n=len(spec['order']);plans=[]
  for reverse in [False,True]:
   order=spec['order'][::(-1 if reverse else 1)]
   for start in range(n):
    child=copy.deepcopy(spec);child['order']=order[start:]+order[:start];p=C.profile(child);plans.append((p['peak_cut'],p['cut_area'],reverse,start,child))
  if ps and ps['scalar_updates']<100000:selected=plans
  else:
   chosen={(z[2],z[3]):z for z in sorted(plans,key=lambda z:(z[0],z[1]))[:8]}
   for z in plans:
    if z[3] in {int(k*n/8) for k in range(8)}:chosen[z[2],z[3]]=z
   selected=list(chosen.values())
  for width,area,reverse,start,child in selected:
   identity=B.digest({'edges':child['edges'],'order':child['order'],'factor':child['factor']})
   if identity in seen:continue
   seen.add(identity);entry={'seed':seed,'reverse':reverse,'start':start,'width':width};limit=best['stats']['scalar_updates'] if best else 20000000
   try:
    p,s=B.audit(child,max_slots=200000,max_updates=limit);entry.update(work=s['scalar_updates'],slots=s['peak_live_monomial_slots'])
    if pp is not None:assert p==pp
    if best is None or s['scalar_updates']<best['stats']['scalar_updates']:best={'spec':child,'stats':s,'moves':moves,'poly':p}
   except RuntimeError as error:entry['excluded']=str(error)
   trials.append(entry)
  print(name,j,seed,'rotation best',best['stats']['scalar_updates'] if best else None,'seconds',round(time.perf_counter()-t,1),flush=True)
 cert=None
 if best:
  if best['stats']['scalar_updates']<150000:bs,ss,cert=K.refine(best['spec'],200000,block=5,max_passes=16)
  else:bs,ss,cert=K.refine(best['spec'],200000,block=4,max_passes=1,stride=4)
  best.update(spec=bs,stats=ss);B.replay_moves(original['source_spec'],best['moves'],bs)
  fp,fs=F.audit(bs);sp,ts=S.audit(bs);assert fp==sp==best['poly']
  entry={'diagram':name,'core_power':j,'source_spec':original['source_spec'],'previous_spec':previous,'previous_stats':ps,'selected_spec':bs,'selected_stats':ss,'selected_moves':best['moves'],'polynomial':B.U.encode(best['poly']),'coalesced_stats':fs,'shared_stats':ts,'block_certificate':cert,'trials':trials,'seconds':time.perf_counter()-t}
 else:entry={'diagram':name,'core_power':j,'previous_spec':previous,'previous_stats':ps,'failed':True,'trials':trials,'seconds':time.perf_counter()-t}
 r['records'].append(entry);target.write_bytes(gzip.compress(json.dumps(r).encode(),mtime=0));print('DONE',name,j,'old',ps['scalar_updates'] if ps else None,'new',entry.get('selected_stats',{}).get('scalar_updates'),'shared',entry.get('shared_stats',{}).get('total_updates_including_templates'),'seconds',round(entry['seconds'],1),flush=True)
r['complete']=True;target.write_bytes(gzip.compress(json.dumps(r).encode(),mtime=0));print('COMPLETE SLIDES',flush=True)
