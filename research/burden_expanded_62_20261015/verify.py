"""Exact production and independent grouped-update checks; no matrices."""
import gzip,json,sys,re
from pathlib import Path
from collections import Counter
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import structural_burden as B
import burden_minimize as M
import burden_block_search as K
import shared_polynomial_burden as S
import coalesced_burden as F
H=Path(__file__).resolve().parent;load=lambda p:json.loads(gzip.decompress(p.read_bytes()))

def grouping_counts(spec,ss,fs):
 edges=B.U.edges_of(spec);states={():{(0,0,0,0):1}};done=set();sw=cw=prep=0
 for i,v in enumerate(spec['order']):
  a=Counter();b=Counter();lengths={};pr=0
  for key,p in states.items():
   frozen=tuple(sorted(p.items()));lengths[key]=len(p)
   for exponent,pair in B.PAIRS:
    target,loops=B.G.step_match(key,v,pair,edges,done)
    for (e,x,xp,y),coeff in B.quotient(B.G.factor_loops(loops).d).items():
     shift=(e+exponent,x,xp,y);a[target,frozen,shift]+=coeff;b[key,target,shift]+=coeff;pr+=1
  sc=sum(len(p) for (target,p,shift),coeff in a.items() if coeff);fc=sum(lengths[key] for (key,target,shift),coeff in b.items() if coeff)
  assert (sc,pr)==(ss['trace'][i]['application_updates'],ss['trace'][i]['template_updates'])
  assert (fc,pr)==(fs['trace'][i]['application_updates'],fs['trace'][i]['template_updates'])
  states,row=M.step(states,v,edges,done);done.add(v);sw+=sc;cw+=fc;prep+=pr
 p=states.get((),{})
 for factor in [B.quotient(B.U.decode(spec['factor'])),B.quotient(B.G.factor_loops(spec['loops']).d)]:
  cost=len(p)*len(factor);sw+=cost;cw+=cost;p=B.U.multiply(p,factor)
 assert sw+prep==ss['total_updates_including_templates'] and cw+prep==fs['total_updates_including_templates']
 return p

r=load(H/'slides.json.gz');assert r['complete'];expected={(n,j) for n in ['left','right'] for j in range(10)};assert {(x['diagram'],x['core_power']) for x in r['records']}==expected
prior=load(ROOT/'research/burden_62_811_20261015/6_2_refined.json.gz');old={(x['diagram'],x['core_power']):x for x in prior['records']};result={'records':[],'complete':False,'annihilation_started':False,'global_minimum_proved':False}
for row in r['records']:
 if row.get('failed'):result['records'].append({'diagram':row['diagram'],'core_power':row['core_power'],'failed':True});continue
 p,s=B.production_audit(row['selected_spec']);assert B.U.encode(p)==row['polynomial'];B.replay_moves(row['source_spec'],row['selected_moves'],row['selected_spec'])
 for key in ['scalar_updates','peak_live_monomial_slots']:assert s[key]==row['selected_stats'][key]
 previous=old[row['diagram'],row['core_power']]
 if previous['exact_local_complete']:
  assert previous['polynomial']==row['polynomial']
  for key in ['scalar_updates','peak_live_monomial_slots']:assert previous['stats'][key]==row['previous_stats'][key]
 else:
  pp,ps=B.audit(row['previous_spec'],max_slots=2000000,max_updates=20000000);assert pp==p
  for key in ['scalar_updates','peak_live_monomial_slots']:assert ps[key]==row['previous_stats'][key]
 fp,fs=F.audit(row['selected_spec']);sp,ss=S.audit(row['selected_spec']);assert p==fp==sp and fs==row['coalesced_stats'] and ss==row['shared_stats'];assert grouping_counts(row['selected_spec'],ss,fs)==p
 local=row['block_certificate']['all_windows_no_improvement']
 if local:
  _,_,c=K.refine(row['selected_spec'],200000,block=5,max_passes=1);assert c['all_windows_no_improvement'] and not c['accepted']
 result['records'].append({'diagram':row['diagram'],'core_power':row['core_power'],'production_updates':s['scalar_updates'],'production_source_sha256':s['source_sha256'],'shared_updates':ss['total_updates_including_templates'],'coalesced_updates':fs['total_updates_including_templates'],'exact_polynomial_equal':True,'independent_template_counts_verified':True,'block5_local_verified':local})
 (H/'verification.json').write_text(json.dumps(result,indent=2)+'\n');print(row['diagram'],row['core_power'],'verified',s['scalar_updates'],ss['total_updates_including_templates'],flush=True)
for name in ['U','V']:
 pilot=load(H/(name+'_0_pilot.json.gz'));assert pilot['complete']
 for trial in pilot['trials']:
  if 'excluded' in trial:
   slots,updates=map(int,re.search(r'slots=(\d+), updates=(\d+)',trial['excluded']).groups());assert slots>200000 or updates>20000000
 result[name+'_zero_core_pilot']={'trials':len(pilot['trials']),'completed_plan_found':pilot['best'] is not None,'scope':'only recorded orders and budgets, no global infeasibility claim'}
result['complete']=True;(H/'verification.json').write_text(json.dumps(result,indent=2)+'\n');print('COMPLETE',flush=True)
