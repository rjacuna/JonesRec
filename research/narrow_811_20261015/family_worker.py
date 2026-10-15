"""Compile every input in the geometry-bounded alternative 8_11 family."""
from pilot import *
import argparse
ap=argparse.ArgumentParser();ap.add_argument('name',choices=('U','V','left','right'));args=ap.parse_args()
identity=json.loads((HERE/'candidate_identity.json').read_text())
rank=14;bound=max(min(v['intersections'][:2])+rank-1 for v in identity['support'].values());slide_max=bound-rank
pilot=json.loads(gzip.decompress((HERE/'pilot.json.gz').read_bytes()))['families']['19']
cached={(r['diagram'],r['core_power']):r for r in pilot['records']}
pp={n:[tuple(__import__('fractions').Fraction(c) for c in v) for v in p] for n,p in pilot['source_polygons'].items()}
result={'knot':'8_11','presentation':[27,19],'reflect_z':True,'rank':rank,'support_bound':bound,'slide_maximum_core_power':slide_max,'metric':'peak crossing-graph edge cut','records':[],'skein_contraction_performed':False,'all_required_inputs_compiled':False}
checkpoint=HERE/f'family_{args.name}.json.gz'
if checkpoint.exists():
 old=json.loads(gzip.decompress(checkpoint.read_bytes()));cached.update({(r['diagram'],r['core_power']):r for r in old['records']})
print('SUPPORT',bound,'SLIDES',slide_max,flush=True)
for name in (args.name,):
 for j in range((rank-1 if name in ('U','V') else slide_max)+1):
  if (name,j) in cached:row=cached[name,j]
  else:
   t=time.perf_counter();spec,_=U.compile_diagram([as_curve(pp[name])]+basis(j),r3=200,beam=50)
   row={'diagram':name,'core_power':j,'seconds':time.perf_counter()-t,**profile(U.edges_of(spec),spec['order']),'original_crossings':spec['original_crossings'],'spec':spec}
  result['records'].append(row)
  checkpoint.write_bytes(gzip.compress(json.dumps(result).encode(),mtime=0))
  print(json.dumps({k:v for k,v in row.items() if k!='spec'}),flush=True)
result['all_required_inputs_compiled']=False
result['selected_family_complete']=True
result['maximum_peak_cut']=max(r['peak_cut'] for r in result['records'])
checkpoint.write_bytes(gzip.compress(json.dumps(result).encode(),mtime=0))
print('COMPLETE',len(result['records']),result['maximum_peak_cut'],flush=True)
