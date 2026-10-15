"""Finish near-complete right pilot and test sparse exact adjacent swaps."""
import copy,gzip,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import structural_burden as B
import burden_minimize as M
import coalesced_burden as F
import shared_polynomial_burden as S
H=Path(__file__).resolve().parent;load=lambda p:json.loads(gzip.decompress(p.read_bytes()))
old=load(ROOT/'research/burden_62_811_20261015/8_11_refined.json.gz');base=load(ROOT/'research/burden_62_811_20261015/8_11_envelope.json.gz');rows=[]
for name in ['left','right']:
 pilot=load(H/(name+'_0.json.gz'));best=pilot.get('best');reference=None
 if best is None:
  trial=next(x for x in pilot['trials'] if x.get('escalated'))
  source=next(x for x in base['records'] if x['diagram']==name and x['core_power']==0)
  previous=next(x for x in old['records'] if x['diagram']==name and x['core_power']==0)
  spec=copy.deepcopy(previous['selected_spec'] if trial['seed']=='prefix' else source['source_spec']);order=spec['order'][::(-1 if trial['reverse'] else 1)];j=trial['start'];spec['order']=order[j:]+order[:j]
  try:p,stats=B.audit(spec,max_slots=2000000,max_updates=75000000);best={'spec':spec,'stats':stats,'polynomial':B.U.encode(p),'moves':source['certificate']['moves'] if trial['seed']=='prefix' else []};reference={'extra_completion_budget':{'slots':2000000,'updates':75000000},'trial':trial}
  except RuntimeError as e:rows.append({'diagram':name,'failed':str(e)});print(name,'FAILED',e,flush=True);continue
 initial=copy.deepcopy(best);spec=copy.deepcopy(best['spec']);stats=copy.deepcopy(best['stats']);edges=B.U.edges_of(spec);trace=copy.deepcopy(stats['trace']);n=len(spec['order'])
 ranked=sorted(range(n-1),key=lambda i:trace[i]['scalar_updates']+trace[i+1]['scalar_updates'],reverse=True);selected=[]
 for i in ranked:
  if all(abs(i-j)>1 for j in selected):selected.append(i)
  if len(selected)==8:break
 selected=set(selected);states={():{(0,0,0,0):1}};done=set();tests=[];delta=0;i=0;t=time.perf_counter()
 while i<n:
  v=spec['order'][i]
  first,r1=M.step(states,v,edges,done,max_slots=2000000);assert first is not None
  if i not in selected:states=first;done.add(v);i+=1;continue
  w=spec['order'][i+1];both,r2=M.step(first,w,edges,done|{v},max_slots=2000000);assert both is not None
  alt,a1=M.step(states,w,edges,done,max_slots=2000000);a2=None;altboth=None
  if alt is not None:altboth,a2=M.step(alt,v,edges,done|{w},max_slots=2000000)
  test={'position':i,'old_work':r1['scalar_updates']+r2['scalar_updates'],'accepted':False}
  assert test['old_work']==trace[i]['scalar_updates']+trace[i+1]['scalar_updates']
  if altboth is not None:
   assert altboth==both;cost=a1['scalar_updates']+a2['scalar_updates'];test['alternative_work']=cost
   if cost<test['old_work']:
    spec['order'][i:i+2]=[w,v];delta+=cost-test['old_work'];trace[i:i+2]=[dict(a1,layer=i+1),dict(a2,layer=i+2)];test['accepted']=True
  else:test['alternative_exceeds_slots']=True
  states=both;done|={v,w};tests.append(test);i+=2
  print(name,'pair',test,'seconds',round(time.perf_counter()-t,1),flush=True)
 # The suffix frontiers are identical after every tested pair. Include final factors.
 p=states.get((),{})
 for factor in [B.quotient(B.U.decode(spec['factor'])),B.quotient(B.G.factor_loops(spec['loops']).d)]:p=B.U.multiply(p,factor)
 assert B.U.encode(p)==initial['polynomial'];stats.update(scalar_updates=stats['scalar_updates']+delta,peak_live_monomial_slots=max(x['live_slots'] for x in trace),peak_states=max(x['states'] for x in trace),trace=trace)
 stats['seconds']=None
 del states,first,both,alt,altboth
 row={'diagram':name,'core_power':0,'initial':initial,'selected_spec':spec,'selected_stats':stats,'selected_moves':best['moves'],'polynomial':initial['polynomial'],'tested_pairs':tests,'completion_extension':reference,'local_minimum_proved':False}
 rows.append(row);(H/'small_results.json.gz').write_bytes(gzip.compress(json.dumps({'records':rows,'complete':False,'annihilation_started':False}).encode(),mtime=0))
 print(name,'NATIVE',initial['stats']['scalar_updates'],'->',stats['scalar_updates'],flush=True)
 fp,fs=F.audit(spec);assert B.U.encode(fp)==row['polynomial'];row['coalesced_stats']=fs
 print(name,'COALESCED',fs['total_updates_including_templates'],flush=True)
 sp,ss=S.audit(spec);assert sp==fp;row['shared_stats']=ss
 print(name,'SHARED',ss['total_updates_including_templates'],flush=True)
 (H/'small_results.json.gz').write_bytes(gzip.compress(json.dumps({'records':rows,'complete':False,'annihilation_started':False}).encode(),mtime=0))
(H/'small_results.json.gz').write_bytes(gzip.compress(json.dumps({'records':rows,'complete':True,'annihilation_started':False}).encode(),mtime=0));print('COMPLETE',flush=True)
