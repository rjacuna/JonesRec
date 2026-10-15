import gzip,json
from pathlib import Path
H=Path(__file__).resolve().parent;summary={'annihilation_started':False,'knots':{}}
for name in ['6_2','8_11']:
 d=json.loads(gzip.decompress((H/(name+'_envelope.json.gz')).read_bytes()));rs=d['records'];a=sum(r['certificate']['baseline']['transition_update_bound'] for r in rs);b=sum(r['certificate']['selected']['transition_update_bound'] for r in rs)
 result={'diagrams':len(rs),'envelope_local_minima':sum(r['certificate']['R3_local_certificate']['complete'] for r in rs),'envelope_improved_inputs':sum(r['certificate']['selected']['transition_update_bound']<r['certificate']['baseline']['transition_update_bound'] for r in rs),'total_envelope_before':a,'total_envelope_after':b,'envelope_reduction_percent':float(100*(a-b)/a),'peak_width_before':max(r['certificate']['baseline']['peak_cut'] for r in rs),'peak_width_after':max(r['certificate']['selected']['peak_cut'] for r in rs),'marked_R3_moves':sum(len(r['certificate']['moves']) for r in rs),'order_swaps':sum(sum(x['order']['accepted_swaps'] for x in r['certificate']['history']) for r in rs)}
 p=H/(name+'_verification.json')
 if p.exists():
  v=json.loads(p.read_text());actual=[r for r in v['records'] if r['exact_local_verified']];result.update(exact_arithmetic_local_minima=len(actual),exact_subset_work_before=sum(r['baseline_work'] for r in actual),exact_subset_work_after=sum(r['work'] for r in actual),verification_complete=v.get('complete',False))
  if actual:
   result['exact_subset_reduction_percent']=100*(1-result['exact_subset_work_after']/result['exact_subset_work_before'])
   result['exact_subset_improved_inputs']=sum(r['work']<r['baseline_work'] for r in actual)
   result['exact_subset_peak_slots_before']=max(r['baseline_slots'] for r in actual)
   result['exact_subset_peak_slots_after']=max(r['slots'] for r in actual)
 summary['knots'][name]=result
(H/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary,indent=2))
