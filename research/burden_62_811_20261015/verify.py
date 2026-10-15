"""Replay local neighborhoods; no matrices, stores or annihilation routines."""
import gzip,json,re,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import structural_envelope as C
import structural_burden as B
import burden_minimize as M
from skein_store import digest
H=Path(__file__).resolve().parent

def independent_measure(spec):
 e=B.U.edges_of(spec);budgets=[0,0];positions={v:i for i,v in enumerate(spec['order'])};delta=[0]*(len(positions)+1)
 for h,(other,w) in e.items():
  assert e[other]==(h,tuple(-z for z in w))
  if h<other:
   for k in range(2):budgets[k]+=abs(w[k])
   a,b=sorted((positions[h[0]],positions[other[0]]));delta[a]+=1;delta[b]-=1
 cuts=[];boundary=0
 for change in delta[:-1]:boundary+=change;cuts.append(boundary)
 assert sorted(spec['order'])==list(range(len(e)//4))
 d=(2*budgets[0]+1)*(2*budgets[1]+1);s=[1]
 for i,c in enumerate(cuts,1):
  matching=1
  for j in range(c-1,0,-2):matching*=j
  s.append(matching*d**(c//2)*(10*i+1)*(2*i+1)**2)
 return {'transition_update_bound':8*sum(s[:-1]),'peak_frontier_slot_bound':max([a+b for a,b in zip(s,s[1:])] or [1]),'winding_budgets':budgets,'peak_cut':max(cuts,default=0),'crossings':len(cuts),'cut_area':sum(cuts)}

name=sys.argv[1];source=json.loads(gzip.decompress((H/(name+'_envelope.json.gz')).read_bytes()));refined=json.loads(gzip.decompress((H/(name+'_refined.json.gz')).read_bytes()));assert source['complete'] and refined['complete']
expected={(n,j) for n in ('U','V','left','right') for j in range((6 if n in ('U','V') else 10) if name=='6_2' else (14 if n in ('U','V') else 26))}
assert {(r['diagram'],r['core_power']) for r in source['records']}==expected
assert {(r['diagram'],r['core_power']) for r in refined['records']}==expected
parent=json.loads(gzip.decompress((H.parent/source['source']).read_bytes()));assert digest(parent)==source['source_sha256']
original=parent['families']['7']['records'] if name=='6_2' else parent['records'];original={(r['diagram'],r['core_power']):r['spec'] for r in original}
summary={'knot':name,'envelope_local_minima':0,'envelope_adjacent_neighbors_checked':0,'envelope_R3_neighbors_checked':0,'exact_arithmetic_local_minima':0,'exact_adjacent_neighbors_checked':0,'exact_R3_neighbors_checked':0,'production_kernel_audits':0,'global_minimum_proved':False,'annihilation_started':False,'records':[]}
for row,actual in zip(source['records'],refined['records']):
 assert (row['diagram'],row['core_power'])==(actual['diagram'],actual['core_power'])
 assert row['source_spec']==original[row['diagram'],row['core_power']]
 spec=row['selected_spec'];cert=row['certificate'];cap=cert['slot_cap'];m=independent_measure(spec)
 assert m==cert['selected'] and independent_measure(row['source_spec'])==cert['baseline']
 B.replay_moves(row['source_spec'],cert['moves'],spec)
 for i in range(len(spec['order'])-1):
  child=dict(spec,order=list(spec['order']));child['order'][i:i+2]=reversed(child['order'][i:i+2]);cm=independent_measure(child)
  assert cm['peak_frontier_slot_bound']>cap or cm['transition_update_bound']>=m['transition_update_bound']
  summary['envelope_adjacent_neighbors_checked']+=1
 tests=[]
 for child,move in C.children(spec):
  cm=independent_measure(child);tests.append({'face':move['face'],**cm});assert cm['peak_frontier_slot_bound']>cap or cm['transition_update_bound']>=m['transition_update_bound']
 assert tests==cert['R3_local_certificate']['neighbors'];summary['envelope_R3_neighbors_checked']+=len(tests);summary['envelope_local_minima']+=1
 info={'diagram':row['diagram'],'core_power':row['core_power'],'envelope_local_verified':True}
 if actual['exact_local_complete']:
  final=actual['selected_spec'];B.replay_moves(row['source_spec'],actual['selected_moves'],final)
  poly,stats=B.production_audit(final)
  summary['production_engine']={'version':stats['engine_version'],'evaluate_source_sha256':stats['source_sha256']}
  baseline_poly,baseline_stats=B.audit(row['source_spec'],max_slots=2000000)
  assert baseline_poly==poly
  assert stats['scalar_updates']<=baseline_stats['scalar_updates']
  info.update(baseline_work=baseline_stats['scalar_updates'],baseline_slots=baseline_stats['peak_live_monomial_slots'])
  assert B.U.encode(poly)==actual['polynomial']
  for k in ['scalar_updates','peak_live_monomial_slots']:assert stats[k]==actual['stats'][k]
  _,ss,local=M.refine_order(final,200000,max_passes=1);assert local['no_improving_adjacent_swap'] and not local['swaps']
  tests=[]
  for child,move in C.children(final):
   try:cp,cs=B.audit(child,max_slots=200000,max_updates=stats['scalar_updates'])
   except RuntimeError as error:
    slots,updates=map(int,re.search(r'slots=(\d+), updates=(\d+)',str(error)).groups());assert slots>200000 or updates>stats['scalar_updates'];tests.append({'face':move['face'],'excluded':True});continue
   assert cp==poly and cs['scalar_updates']>=stats['scalar_updates'];tests.append({'face':move['face'],'excluded':False})
  summary['exact_arithmetic_local_minima']+=1;summary['exact_adjacent_neighbors_checked']+=len(final['order'])-1;summary['exact_R3_neighbors_checked']+=len(tests);summary['production_kernel_audits']+=1;info.update(exact_local_verified=True,work=stats['scalar_updates'],slots=stats['peak_live_monomial_slots'])
 else:info['exact_local_verified']=False
 summary['records'].append(info);(H/(name+'_verification.json')).write_text(json.dumps(summary,indent=2)+'\n');print(name,row['diagram'],row['core_power'],'verified',info['exact_local_verified'],flush=True)
summary['complete']=True;(H/(name+'_verification.json')).write_text(json.dumps(summary,indent=2)+'\n');print('COMPLETE',name,summary['envelope_local_minima'],summary['exact_arithmetic_local_minima'],flush=True)
