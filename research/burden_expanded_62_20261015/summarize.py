import gzip,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import structural_burden as B
H=Path(__file__).resolve().parent;load=lambda p:json.loads(gzip.decompress(p.read_bytes()));r=load(H/'slides.json.gz');rows=[x for x in r['records'] if not x.get('failed')];prior=[x for x in rows if x['core_power']<9]
def totals(rs):
 old=sum(x['previous_stats']['scalar_updates'] for x in rs);new=sum(x['selected_stats']['scalar_updates'] for x in rs);f=sum(x['coalesced_stats']['total_updates_including_templates'] for x in rs);s=sum(x['shared_stats']['total_updates_including_templates'] for x in rs)
 return {'inputs':len(rs),'previous_updates':old,'selected_native_updates':new,'coalesced_including_template_updates':f,'shared_including_template_updates':s,'native_reduction_percent':100*(1-new/old),'shared_reduction_percent':100*(1-s/old),'previous_peak_slots':max(x['previous_stats']['peak_live_monomial_slots'] for x in rs),'selected_peak_slots':max(x['selected_stats']['peak_live_monomial_slots'] for x in rs),'previous_peak_width':max(B.profile(x['previous_spec'])['peak_cut'] for x in rs),'selected_peak_width':max(B.profile(x['selected_spec'])['peak_cut'] for x in rs)}
s={'knot':'6_2','scope':'slides only; U/V unresolved','annihilation_started':False,'search_complete':r['complete'],'all_slides':totals(rows),'previously_certified_18_slide_subset':totals(prior),'block5_local_certificates':sum(x['block_certificate']['all_windows_no_improvement'] for x in rows),'global_minimum_proved':False,'pilots':{}}
for n in ['U','V']:
 p=load(H/(n+'_0_pilot.json.gz'));s['pilots'][n]={'core_power':0,'tested_orders':len(p['trials']),'completed_plan_found':p['best'] is not None,'pilot_complete':p['complete']}
if (H/'verification.json').exists():s['verification_complete']=json.loads((H/'verification.json').read_text())['complete']
if (H/'benchmark.json').exists():s['median_seconds']=json.loads((H/'benchmark.json').read_text())['median_seconds']
if (H/'tree_pilot.json').exists():
 t=json.loads((H/'tree_pilot.json').read_text());s['tree_pilots']={'tested':len(t),'completed':sum('stats' in x for x in t)}
if (H/'baseline_power9_verification.json').exists():s['new_power9_baselines_independently_verified']=json.loads((H/'baseline_power9_verification.json').read_text())['complete']
(H/'summary.json').write_text(json.dumps(s,indent=2)+'\n');print(json.dumps(s,indent=2))
