"""Capped cyclic/reversal pilots before any larger 6_2 family expansion."""
import copy,gzip,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import structural_burden as B
H=Path(__file__).resolve().parent;load=lambda p:json.loads(gzip.decompress(p.read_bytes()))
old=load(ROOT/'research/burden_62_811_20261015/6_2_refined.json.gz');base=load(ROOT/'research/burden_62_811_20261015/6_2_envelope.json.gz')
for name in ['U','V']:
 row=next(x for x in old['records'] if x['diagram']==name and x['core_power']==0);source=next(x for x in base['records'] if x['diagram']==name and x['core_power']==0)
 target=H/(name+'_0_pilot.json.gz')
 if target.exists() and load(target)['complete']:continue
 result={'diagram':name,'core_power':0,'source_spec':source['source_spec'],'trials':[],'complete':False,'annihilation_started':False};best=None;t=time.perf_counter()
 if target.exists():result=load(target);best=result.get('best')
 completed={(x['seed'],x['reverse'],x['start']) for x in result['trials']}
 result['selection']='U exhaustive cyclic/reversal; V union of best eight cut profiles and eight evenly spaced starts per direction, per seed'
 seeds=[('prefix',row['selected_spec'],source['certificate']['moves']),('original',source['source_spec'],[])]
 seen=set()
 for seed,spec,moves in seeds:
  selected=None
  if name=='V':
   plans=[];n=len(spec['order'])
   for rr in [False,True]:
    oo=spec['order'][::(-1 if rr else 1)]
    for jj in range(n):
     cc=dict(spec,order=oo[jj:]+oo[:jj]);pp=B.profile(cc);plans.append((pp['peak_cut'],pp['cut_area'],rr,jj))
   selected={(z[2],z[3]) for z in sorted(plans)[:8]}|{(rr,int(k*n/8)) for rr in [False,True] for k in range(8)}
  for rev in [False,True]:
   order=spec['order'][::(-1 if rev else 1)]
   for j in range(len(order)):
    if (seed,rev,j) in completed or (selected is not None and (rev,j) not in selected):continue
    child=copy.deepcopy(spec);child['order']=order[j:]+order[:j];identity=B.digest({'edges':child['edges'],'order':child['order'],'factor':child['factor']})
    if identity in seen:continue
    seen.add(identity);entry={'seed':seed,'reverse':rev,'start':j};cap=best['stats']['scalar_updates'] if best else 20000000
    try:
     p,s=B.audit(child,max_slots=200000,max_updates=cap);entry.update(work=s['scalar_updates'],slots=s['peak_live_monomial_slots'])
     if best is None or s['scalar_updates']<best['stats']['scalar_updates']:best={'spec':child,'stats':s,'polynomial':B.U.encode(p),'moves':moves,'seed':entry}
    except RuntimeError as error:entry['excluded']=str(error)
    result['trials'].append(entry)
    if len(result['trials'])%20==0:print(name,len(result['trials']),'best',best['stats']['scalar_updates'] if best else None,'seconds',round(time.perf_counter()-t,1),flush=True)
    result.update(best=best,seconds=time.perf_counter()-t);target.write_bytes(gzip.compress(json.dumps(result).encode(),mtime=0))
 result.update(complete=True,best=best,seconds=time.perf_counter()-t);target.write_bytes(gzip.compress(json.dumps(result).encode(),mtime=0));print('COMPLETE',name,'best',best['stats']['scalar_updates'] if best else None,'seconds',round(result['seconds'],1),flush=True)
