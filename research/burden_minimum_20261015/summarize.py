"""Report upper bounds and exact/local minimum scopes separately."""
import gzip,json
from pathlib import Path
H=Path(__file__).resolve().parent;ROOT=H.parents[1];out={}
for name in ('5_2','6_1'):
 r=json.loads(gzip.decompress((H/name/'polished.json.gz').read_bytes()));old=json.loads(gzip.decompress((ROOT/'research/burden_search_20261015'/name/'receipt.json.gz').read_bytes()));v=json.loads((H/name/'verification.json').read_text());a=json.loads((H/name/'annihilation.json').read_text())
 current=r['selected_burden'];prior=r['previous_burden'];initial=old['baseline_burden']
 assert v['all_production_counts_verified'] and a['fresh_annihilation_check']['stored_A_in_Ann_J']
 lower=0;memorylower=1
 for row in r['records']:
  s=row['selected_spec'];F=row['selected_stats']['final_terms'];n=len(s['order'])
  assert len(s['factor'])==1 and not s['loops'] and F>0
  # Fixed selected graph, nonzero output, monomial final factors. Every
  # pre-final layer has >=2 updates; the last has >=F; final factors add 2F.
  lower+=3*F+2*(n-1) if n else 2*F
  memorylower=max(memorylower,F+1 if n else 1)
 out[name]={'inputs':len(r['records']),'previous':prior,'original':initial,'best_found':current,'additional_work_reduction_percent':100*(1-current['scalar_updates']/prior['scalar_updates']),'additional_peak_reduction_percent':100*(1-current['peak_live_monomial_slots']/prior['peak_live_monomial_slots']),'work_reduction_from_original_percent':100*(1-current['scalar_updates']/initial['scalar_updates']),'peak_reduction_from_original_percent':100*(1-current['peak_live_monomial_slots']/initial['peak_live_monomial_slots']),'adjacent_order_local_minima':v['local_order_optima_verified'],'single_R3_local_minima':v['R3_local_optima_verified'],'exact_fixed_graph_order_minima':v['exact_fixed_graph_order_minima'],'exact_minima':[{'diagram':x['diagram'],'core_power':x['core_power'],'crossings':len(x['selected_spec']['order']),'work':x['selected_stats']['scalar_updates']} for x in r['records'] if x['exact_order_certificate']],'exhausted_small_orbit':v['small_orbit'],'weak_fixed_graph_lower_bound':{'scalar_updates':lower,'peak_live_slots':memorylower,'scope':'selected fixed graphs only; NOT all presentations'},'global_minimum_proved':False,'fresh_annihilation_residual':a['fresh_annihilation_check']['residual']}
(H/'summary.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
