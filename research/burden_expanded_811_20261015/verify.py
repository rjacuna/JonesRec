"""Verify completed zero-core slides, exact counter savings, and pilot caps."""
import gzip,json,sys,re
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import structural_burden as B
import coalesced_burden as F
import shared_polynomial_burden as S
from grouping_verification import grouping_counts
H=Path(__file__).resolve().parent;load=lambda p:json.loads(gzip.decompress(p.read_bytes()));r=load(H/'small_results.json.gz');base=load(ROOT/'research/burden_62_811_20261015/8_11_envelope.json.gz');assert r['complete'];out={'records':[],'complete':False,'annihilation_started':False,'global_minimum_proved':False}
for row in r['records']:
 if 'failed' in row:continue
 name=row['diagram'];source=next(x for x in base['records'] if x['diagram']==name and x['core_power']==0)
 B.replay_moves(source['source_spec'],row['selected_moves'],row['selected_spec']);p,s=B.production_audit(row['selected_spec']);assert B.U.encode(p)==row['polynomial']==row['initial']['polynomial']
 for key in ['scalar_updates','peak_live_monomial_slots']:assert s[key]==row['selected_stats'][key]
 # Reconstruct the exact total from the certified transition trace and the
 # unchanged two final multiplications. Only disjoint pair transitions changed.
 delta=sum(x['alternative_work']-x['old_work'] for x in row['tested_pairs'] if x['accepted']);assert s['scalar_updates']==row['initial']['stats']['scalar_updates']+delta
 fs=row['coalesced_stats'];ss=row['shared_stats'];assert grouping_counts(row['selected_spec'],ss,fs)==p
 # Fresh prototype runs check that the saved definition counts refer to the
 # actual implementation, including every template-building addition.
 fp,ff=F.audit(row['selected_spec']);sp,tt=S.audit(row['selected_spec']);assert fp==sp==p and ff==fs and tt==ss
 out['records'].append({'diagram':name,'core_power':0,'production_updates':s['scalar_updates'],'production_peak_slots':s['peak_live_monomial_slots'],'coalesced_updates':fs['total_updates_including_templates'],'shared_updates':ss['total_updates_including_templates'],'production_source_sha256':s['source_sha256'],'exact_outputs_equal':True,'independent_template_counts_verified':True,'global_or_local_minimum_proved':False})
 (H/'verification.json').write_text(json.dumps(out,indent=2)+'\n');print(name,'VERIFIED',s['scalar_updates'],ss['total_updates_including_templates'],flush=True)
for name in ['left','right','U','V']:
 pilot=load(H/(name+'_0.json.gz'));assert pilot['complete']
 for t in pilot['trials']:
  if 'excluded' in t:
   slots,updates=map(int,re.search(r'slots=(\d+), updates=(\d+)',t['excluded']).groups());assert slots>t['slot_cap'] or updates>t['work_cap']
 out[name+'_recorded_sweep_trials']=len(pilot['trials'])
assert json.loads((H/'planner_verification.json').read_text())['complete']
for t in json.loads((H/'trees.json').read_text()):
 if 'excluded' in t:
  field='slot_cap' if 'slot' in t['excluded'] else 'work_cap';count,limit=map(int,re.search(r': (\d+)>(\d+)',t['excluded']).groups());assert limit==t[field] and count>limit
out['complete']=True;(H/'verification.json').write_text(json.dumps(out,indent=2)+'\n');print('COMPLETE',flush=True)
