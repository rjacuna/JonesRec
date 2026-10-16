"""Build a compact auditable receipt from the retained EC2 trial directories."""
import hashlib,json,sys
from pathlib import Path
root=Path(sys.argv[1]);jobs=[]
for path in sorted((root/'results').glob('*/receipt.json')):
 receipt=json.loads(path.read_text());job=receipt['job'];rows=[]
 for record in receipt['results']:
  assert record['knot'] in ('3_1','4_1','5_1','5_2','6_1')
  assert record['U_V_complete'] and record['annihilation_certified']
  assert not record['Hhat_route_started'] and not record.get('resumed_attempt',False)
  assert all(not s.get('reused',False) for s in record['stages'] if s['stage']=='annihilation')
  assert all(x=='0' for x in record['residual'])
  logs=[p for p in path.parent.rglob('timings.jsonl') if p.parent.name==record['knot']]
  assert len(logs)==1
  events=[json.loads(x) for x in logs[0].read_text().splitlines()]
  u=next(e['epoch'] for e in events if e.get('stage')=='matrix_publication' and e.get('slope')=='U' and e['event']=='stage_completed')
  v=min(e['epoch'] for e in events if e.get('slope')=='V' and e['event']=='stage_started')
  assert u<v
  rows.append({k:record[k] for k in ('knot','total_attempt_seconds','stages','residual')})
 counters={}
 for profile in receipt['profiles'].values():
  for name,values in profile['counters'].items():
   aggregate=counters.setdefault(name,{'calls':0,'wall':0.,'cpu':0.})
   for k in aggregate:aggregate[k]+=values[k]
 item={'id':path.parent.name,'job':job,'returncode':receipt['returncode'],'started':receipt['started'],
       'finished':receipt['finished'],'container_wall_seconds':receipt['wall_seconds'],'results':rows,'profiles':counters}
 cohort=path.parent/'cohort_summary.json'
 if cohort.exists():
  c=json.loads(cohort.read_text());item['cohort']={k:c[k] for k in ('wall_seconds','concurrent_knots','workers_per_knot')}
 jobs.append(item)
resources=[]
p=root/'results/resource_samples.jsonl'
if p.exists():
 for line in p.read_text().splitlines():
  try:resources.append(json.loads(line))
  except ValueError:pass
for item in jobs:
 samples=[s for s in resources if item['started']<=s['epoch']<=item['finished']]
 if samples:
  bygroup={}
  for s in samples:bygroup.setdefault(s['cgroup'],[]).append(s)
  rates=[]
  for group in bygroup.values():
   for a,b in zip(group,group[1:]):rates.append((b['cpu']['usage_usec']-a['cpu']['usage_usec'])/1e6/(b['epoch']-a['epoch']))
  def io_bytes(sample,key):
   return sum(int(token.split('=')[1]) for token in sample['io'].split() if token.startswith(key+'='))
  item['sampled_resources']={'cpu_seconds_lower_bound':sum(max(s['cpu']['usage_usec'] for s in group)/1e6 for group in bygroup.values()),
    'memory_peak_bytes_lower_bound':max(s['memory.peak'] for s in samples),'peak_sampled_cpu_equivalents':max(rates,default=0.),
    'written_bytes_lower_bound':sum(max(io_bytes(s,'wbytes') for s in group) for group in bygroup.values())}
manifest={}
for name in ('baseline2','batch1','session1','pool1','shift1','coeff1','reuse1'):
 source=root/'sources'/name
 if source.exists():
  manifest[name]={str(p.relative_to(source)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted((source/'twobridge').glob('*.py'))}
  manifest[name]['twobridge/certify_knot.sage']=hashlib.sha256((source/'twobridge/certify_knot.sage').read_bytes()).hexdigest()
result={'schema':'aws-optimization-session-v1','jobs':jobs,'source_manifests':manifest,'resource_sampling_seconds':.25}
(root/'results/compact_report.json').write_text(json.dumps(result,indent=2)+'\n')
print('VALIDATED',sum(len(j['results']) for j in jobs),'full certificates',len(jobs),'jobs')
