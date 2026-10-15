"""Choose the least-width saved plan for each required marked input."""
import gzip,json
from pathlib import Path
H=Path(__file__).resolve().parent
read=lambda p:json.loads(gzip.decompress(p.read_bytes()))
f=read(H/'coherent_family.json.gz');plans={(r['diagram'],r['core_power']):dict(r,plan_source='coherent_family.json.gz') for r in f['records']}
for path in [H/'pilot.json.gz',H/'complete_candidate.json.gz',H/'family_V.json.gz',H/'family_left.json.gz',H/'family_right.json.gz']:
 obj=read(path);rows=obj['families']['19']['records'] if 'families' in obj else obj['records']
 for r in rows:
  key=r['diagram'],r['core_power'];old=plans[key]
  score=lambda x:(x['peak_cut'],x['cut_area'],x['crossings'])
  if score(r)<score(old):plans[key]=dict(r,plan_source=path.name)
result={k:f[k] for k in ('knot','presentation','reflect_z','rank','support_bound','slide_maximum_core_power','metric','skein_contraction_performed')}
result.update(records=list(plans.values()),all_required_inputs_covered=True,maximum_peak_cut=max(r['peak_cut'] for r in plans.values()),scope='best saved width plans, not a minimality certificate')
(H/'selected_family.json.gz').write_bytes(gzip.compress(json.dumps(result).encode(),mtime=0))
print({n:max(r['peak_cut'] for r in plans.values() if r['diagram']==n) for n in ('U','V','left','right')})
