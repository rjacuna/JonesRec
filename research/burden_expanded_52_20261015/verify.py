"""Independent actual-engine counts and grouping-count derivation; no annihilation."""
import gzip,json,sys,re
from pathlib import Path
from collections import Counter
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import structural_burden as B
import burden_minimize as M
import burden_block_search as K
import structural_envelope as C
import shared_polynomial_burden as S
import coalesced_burden as F
from skein_store import digest
H=Path(__file__).resolve().parent;load=lambda p:json.loads(gzip.decompress(p.read_bytes()));final=load(H/'final.json.gz');assert final['complete'];old=load(ROOT/'research/burden_minimum_20261015/5_2/polished.json.gz')
assert len(final['records'])==20
assert final['parents_sha256']=={'expanded':digest(load(H/'receipt.json.gz')),'rotations':digest(load(H/'rotations.json.gz')),'original':digest(old)}

def grouping_counts(spec,shared_stats,coalesced_stats):
 edges=B.U.edges_of(spec);states={():{(0,0,0,0):1}};done=set();shared=coalesced=preparation=0
 for i,v in enumerate(spec['order']):
  combined=Counter();separate=Counter();lengths={};prep=0
  for key,value in states.items():
   frozen=tuple(sorted(value.items()));lengths[key]=len(value)
   for exponent,pair in B.PAIRS:
    target,loops=B.G.step_match(key,v,pair,edges,done)
    for (a,b,c,d),fc in B.quotient(B.G.factor_loops(loops).d).items():
     shift=(a+exponent,b,c,d);combined[target,frozen,shift]+=fc;separate[key,target,shift]+=fc;prep+=1
  sw=sum(len(frozen) for (target,frozen,shift),c in combined.items() if c)
  cw=sum(lengths[key] for (key,target,shift),c in separate.items() if c)
  assert (sw,prep)==(shared_stats['trace'][i]['application_updates'],shared_stats['trace'][i]['template_updates'])
  assert (cw,prep)==(coalesced_stats['trace'][i]['application_updates'],coalesced_stats['trace'][i]['template_updates'])
  states,row=M.step(states,v,edges,done);done.add(v);shared+=sw;coalesced+=cw;preparation+=prep
 out=states.get((),{})
 for factor in [B.quotient(B.U.decode(spec['factor'])),B.quotient(B.G.factor_loops(spec['loops']).d)]:
  cost=len(out)*len(factor);shared+=cost;coalesced+=cost;out=B.U.multiply(out,factor)
 assert shared+preparation==shared_stats['total_updates_including_templates']
 assert coalesced+preparation==coalesced_stats['total_updates_including_templates']
 return out

result={'records':[],'complete':False,'annihilation_started':False,'global_minimum_proved':False}
for original,row in zip(old['records'],final['records']):
 assert (row['diagram'],row['core_power'])==(original['diagram'],original['core_power'])
 spec=row['selected_spec'];B.replay_moves(row['baseline_spec'],row['selected_moves'],spec)
 poly,stats=B.production_audit(spec);assert B.U.encode(poly)==row['polynomial']==original['merged_polynomial']
 for k in ['scalar_updates','peak_live_monomial_slots']:assert stats[k]==row['selected_stats'][k]
 aa,_=B.audit(row['previous_spec'],merge_meridians=False);bb,_=B.audit(spec,merge_meridians=False);assert aa==bb
 _,ss,cert=K.refine(spec,final['slot_cap'],block=5,max_passes=1);assert cert['all_windows_no_improvement'] and not cert['accepted']
 for child,move in C.children(spec):
  try:cp,cs=B.audit(child,max_slots=final['slot_cap'],max_updates=stats['scalar_updates'])
  except RuntimeError as error:
   slots,updates=map(int,re.search(r'slots=(\d+), updates=(\d+)',str(error)).groups());assert slots>final['slot_cap'] or updates>stats['scalar_updates'];continue
  assert cp==poly and cs['scalar_updates']>=stats['scalar_updates']
 fp,fs=F.audit(spec);sp,ts=S.audit(spec);assert fp==sp==poly and fs==row['coalesced_stats'] and ts==row['shared_stats']
 assert grouping_counts(spec,ts,fs)==poly
 result['records'].append({'diagram':row['diagram'],'core_power':row['core_power'],'work':stats['scalar_updates'],'slots':stats['peak_live_monomial_slots'],'shared':ts['total_updates_including_templates'],'coalesced':fs['total_updates_including_templates'],'generic_unmerged_equality':True,'block5_local_verified':True,'R3_local_verified':True,'independent_template_counts_verified':True,'production_source_sha256':stats['source_sha256']})
 (H/'verification.json').write_text(json.dumps(result,indent=2)+'\n');print(row['diagram'],row['core_power'],'verified',stats['scalar_updates'],ts['total_updates_including_templates'],flush=True)
result['complete']=True;(H/'verification.json').write_text(json.dumps(result,indent=2)+'\n');print('COMPLETE',flush=True)
