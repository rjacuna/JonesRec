import gzip,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import structural_envelope as C
H=Path(__file__).resolve().parent;load=lambda p:json.loads(gzip.decompress(p.read_bytes()));r=load(H/'small_results.json.gz');rows=[x for x in r['records'] if 'failed' not in x];summary={'knot':'8_11','completed_slide_inputs':len(rows),'required_slide_inputs':52,'required_peripheral_inputs':28,'annihilation_started':False,'global_or_local_minimum_proved':False,'records':[]}
for row in rows:
 s=row['selected_stats'];initial=row['initial']['stats'];summary['records'].append({'diagram':row['diagram'],'core_power':0,'first_completed_updates':initial['scalar_updates'],'selected_native_updates':s['scalar_updates'],'coalesced_including_templates':row['coalesced_stats']['total_updates_including_templates'],'shared_including_templates':row['shared_stats']['total_updates_including_templates'],'selected_peak_live_slots':s['peak_live_monomial_slots'],'selected_width':C.profile(row['selected_spec'])['peak_cut'],'final_terms':s['final_terms']})
summary['completed_subset_totals']={'native_updates':sum(x['selected_native_updates'] for x in summary['records']),'coalesced_including_templates':sum(x['coalesced_including_templates'] for x in summary['records']),'shared_including_templates':sum(x['shared_including_templates'] for x in summary['records'])}
summary['sweep_pilots']={}
for n in ['left','right','U','V']:
 p=load(H/(n+'_0.json.gz'));summary['sweep_pilots'][n]={'tested_orders':len(p['trials']),'completed_inside_original_pilot_budgets':p['best'] is not None}
sc=load(H/'scaling.json.gz');assert sc['complete'];summary['scaling']=[{'diagram':x['diagram'],'power':x['core_power'],'excluded':x.get('excluded'),'native_updates':x.get('stats',{}).get('scalar_updates')} for x in sc['records']]
if (H/'verification.json').exists():summary['verification_complete']=json.loads((H/'verification.json').read_text())['complete']
if (H/'tree_comparison.json').exists():
 t=json.loads((H/'tree_comparison.json').read_text());summary['expanded_tree_comparisons']=[{k:x[k] for k in ['diagram','method','excluded'] if k in x} for x in t]
if (H/'baseline_orders.json').exists():summary['forward_order_controls']=json.loads((H/'baseline_orders.json').read_text())
(H/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary,indent=2))
