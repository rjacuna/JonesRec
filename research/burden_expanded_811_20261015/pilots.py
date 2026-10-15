"""Capped order pilots, then selective larger-budget slide escalation."""
import copy,gzip,json,sys,time,re
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import structural_burden as B
import structural_envelope as C
H=Path(__file__).resolve().parent;load=lambda p:json.loads(gzip.decompress(p.read_bytes()))
old=load(ROOT/'research/burden_62_811_20261015/8_11_refined.json.gz');base=load(ROOT/'research/burden_62_811_20261015/8_11_envelope.json.gz')
for name in ['left','right','U','V']:
 target=H/(name+'_0.json.gz')
 if target.exists() and load(target)['complete']:continue
 row=next(x for x in old['records'] if x['diagram']==name and x['core_power']==0);source=next(x for x in base['records'] if x['diagram']==name and x['core_power']==0)
 seeds=[('prefix',row['selected_spec'],source['certificate']['moves']),('original',source['source_spec'],[])]
 result={'diagram':name,'core_power':0,'source_spec':source['source_spec'],'trials':[],'complete':False,'annihilation_started':False,'selection':'zero starts, eight evenly spaced starts per direction, best twelve static cut profiles, per seed'};best=None;seen=set();lookup={};t=time.perf_counter()
 for seed,spec,moves in seeds:
  n=len(spec['order']);pool=[]
  for rev in [False,True]:
   order=spec['order'][::(-1 if rev else 1)]
   for j in range(n):
    child=dict(spec,order=order[j:]+order[:j]);p=C.profile(child);pool.append((p['peak_cut'],p['cut_area'],rev,j,child))
  chosen={(z[2],z[3]):z for z in sorted(pool,key=lambda z:(z[0],z[1]))[:12]}
  for z in pool:
   if z[3] in {int(k*n/8) for k in range(8)}:chosen[z[2],z[3]]=z
  ordered=sorted(chosen.values(),key=lambda z:(z[3]!=0,z[2],z[0],z[1]))
  for width,area,rev,j,child in ordered:
   ident=B.digest({'edges':child['edges'],'order':child['order'],'factor':child['factor']})
   if ident in seen:continue
   seen.add(ident);label=(seed,rev,j);lookup[label]=(child,moves);entry={'seed':seed,'reverse':rev,'start':j,'slot_cap':200000,'work_cap':best['stats']['scalar_updates'] if best else 20000000,'width':width}
   try:
    p,s=B.audit(child,max_slots=entry['slot_cap'],max_updates=entry['work_cap']);entry.update(stats=s,polynomial=B.U.encode(p))
    if best is not None:assert entry['polynomial']==best['polynomial']
    if best is None or s['scalar_updates']<best['stats']['scalar_updates']:best={'spec':child,'stats':s,'polynomial':entry['polynomial'],'moves':moves,'trial':dict(entry)}
   except RuntimeError as error:entry['excluded']=str(error)
   result['trials'].append(entry);result.update(best=best,seconds=time.perf_counter()-t);target.write_bytes(gzip.compress(json.dumps(result).encode(),mtime=0))
   if len(result['trials'])%8==0:print(name,'trials',len(result['trials']),'best',best['stats']['scalar_updates'] if best else None,'seconds',round(result['seconds'],1),flush=True)
 # Only the smallest slide inputs get a few larger probes if all cheap orders fail.
 if best is None and name in ['left','right']:
  failed=[x for x in result['trials'] if 'excluded' in x]
  failed.sort(key=lambda x:(-int(re.search(r'layer (\d+)',x['excluded']).group(1)),int(re.search(r'updates=(\d+)',x['excluded']).group(1))))
  for failed_entry in failed[:4]:
   child,moves=lookup[failed_entry['seed'],failed_entry['reverse'],failed_entry['start']];entry={k:failed_entry[k] for k in ['seed','reverse','start','width']};entry.update(slot_cap=2000000,work_cap=50000000,escalated=True)
   try:
    p,s=B.audit(child,max_slots=2000000,max_updates=50000000);entry.update(stats=s,polynomial=B.U.encode(p));best={'spec':child,'stats':s,'polynomial':entry['polynomial'],'moves':moves,'trial':dict(entry)}
   except RuntimeError as error:entry['excluded']=str(error)
   result['trials'].append(entry);result.update(best=best,seconds=time.perf_counter()-t);target.write_bytes(gzip.compress(json.dumps(result).encode(),mtime=0));print(name,'escalated',entry.get('excluded',entry.get('stats',{}).get('scalar_updates')),'seconds',round(result['seconds'],1),flush=True)
   if best is not None:break
 result.update(complete=True,best=best,seconds=time.perf_counter()-t);target.write_bytes(gzip.compress(json.dumps(result).encode(),mtime=0));print('COMPLETE',name,'best',best['stats']['scalar_updates'] if best else None,'seconds',round(result['seconds'],1),flush=True)
