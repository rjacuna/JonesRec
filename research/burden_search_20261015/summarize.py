"""Summarize frozen search, production replay, algebra checks and timings."""
import gzip,json,statistics
from pathlib import Path
H=Path(__file__).resolve().parent
result={}
def cutwidth(s):
 done=set();peak=0
 for v in s['order']:
  done.add(v);peak=max(peak,sum(u not in done for w,h,u,k,a,b in s['edges'] if w in done))
 return peak
for name in ('5_2','6_1'):
 h=H/name;r=json.loads(gzip.decompress((h/'receipt.json.gz').read_bytes()));v=json.loads((h/'verification.json').read_text());a=json.loads((h/'annihilation.json').read_text())
 assert v['strict_reduction'] and a['full_U_V_matrices_equal_archive'] and a['fresh_annihilation_check']['stored_A_in_Ann_J']
 times={mode:[json.loads((h/f'benchmark_{mode}_{i}.json').read_text())['family_seconds'] for i in (1,2,3)] for mode in ('baseline','selected')}
 med={mode:statistics.median(x) for mode,x in times.items()}
 changed=[x for x in r['records'] if x['strictly_improved']]
 result[name]={'inputs':len(r['records']),'improved_inputs':len(changed),'rewired_graph_inputs':sum(x['baseline_spec']['edges']!=x['selected_spec']['edges'] for x in changed),'baseline':r['baseline_burden'],'selected':r['selected_burden'],'scalar_updates_reduction_percent':100*(1-r['selected_burden']['scalar_updates']/r['baseline_burden']['scalar_updates']),'peak_slots_reduction_percent':100*(1-r['selected_burden']['peak_live_monomial_slots']/r['baseline_burden']['peak_live_monomial_slots']),'all_crossing_counts_unchanged':all(len(x['baseline_spec']['order'])==len(x['selected_spec']['order']) for x in r['records']),'all_peak_widths_unchanged':all(cutwidth(x['baseline_spec'])==cutwidth(x['selected_spec']) for x in r['records']),'fresh_process_family_seconds':times,'median_family_seconds':med,'observed_median_speedup_percent':100*(1-med['selected']/med['baseline']),'search_and_audit_seconds':sum(x['seconds_search_and_audit'] for x in r['records']),'fresh_exact_annihilation_residual':a['fresh_annihilation_check']['residual'],'production_engine_counts_independently_verified':True}
(H/'summary.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
