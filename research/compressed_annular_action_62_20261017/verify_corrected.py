"""Apply the certified mirror/slope convention conversion and verify exact U/V."""
import sys,json,gzip,time,resource,re,os
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'twobridge'))
from sage.all import matrix
from quantum_longitude import K,t,x,Y,SlideReducer
start=time.perf_counter();out=HERE/'verified';out.mkdir(exist_ok=True)
def dump(name,d):
 with (out/name).open('x') as f:json.dump(d,f,indent=2,sort_keys=True);f.flush();os.fsync(f.fileno())
raw=json.loads((HERE/'reverse/columns.json').read_text());values={}
for j in range(6):
 values['U',j]={(-e,b,bp,d):c for e,b,bp,d,c in raw['U'][j]}
 v={}
 for e,b,bp,d,c in raw['U'][j]:v[-e-1,b+1,bp,d]=v.get((-e-1,b+1,bp,d),0)+c
 for e,b,bp,d,c in raw['V'][j]:v[-e-2,b,bp,d]=v.get((-e-2,b,bp,d),0)-c
 values['V',j]={m:c for m,c in v.items() if c}
dump('columns.json',{s:[[[*m,c] for m,c in sorted(values[s,j].items())] for j in range(6)] for s in ('U','V')})
refs=json.loads(gzip.decompress((ROOT/'research/certification_62_20261015/prepared_inputs.json.gz').read_bytes()))
for (s,j),p in values.items():
 expected={tuple(r[:4]):r[4] for r in next(r for r in refs if r['label']==f'{s}:{j}')['result']['polynomial']}
 assert p==expected,(s,j)
poly_seconds=time.perf_counter()-start
st=time.perf_counter()
def to_y(p):return Y(sum(c*K(t)**a*K(x)**(b+bp)*Y.gen()**d for (a,b,bp,d),c in p.items()))
slides={(r['label'].split(':')[0],int(r['label'].split(':')[1])):to_y({tuple(v[:4]):v[4] for v in r['result']['polynomial']}) for r in refs if r['label'].split(':')[0] in ('left','right')}
reducer=SlideReducer(6,{6+j:slides['right',j]-slides['left',j] for j in range(10)})
family=json.loads((ROOT/'research/certification_62_20261015/matrices.json').read_text())
for s in ('U','V'):
 actual=reducer.columns([to_y(values[s,j]) for j in range(6)])*(-K(t)**3)**(-family['framings'][s])
 assert actual==matrix(K,family[s]),s
 dump(s+'_matrix.json',[[str(z) for z in row] for row in actual.rows()])
mat_seconds=time.perf_counter()-st
prep=sum(json.loads(z)['seconds'] for z in (HERE/'thin.log').read_text().splitlines() if z.startswith('{') and json.loads(z).get('stage') in ['U_geometry','V_geometry','U_fixed_tangles','V_fixed_tangles'])
stages=[json.loads(z) for z in (HERE/'reverse.log').read_text().splitlines() if z.startswith('{') and 'stage' in json.loads(z)]
receipt=(HERE/'reverse_process.time').read_text();original_wall=float(re.search(r'([\d.]+) real',receipt)[1]);peak=int(re.search(r'(\d+)\s+maximum resident set size',receipt)[1])
correction=json.loads((HERE/'mirror_slope_identity.json').read_text());current=time.perf_counter()-start
total=prep+original_wall+correction['seconds']+current
result={'complete':True,'all_12_generic_polynomials_equal':True,'all_72_matrix_entries_equal':True,'action_order':9,'raw_observable_states':12870,'boundary_strands':16,'total_seconds_including_preparation_and_verification':total,'timing_scope':'staged: fresh tangle preparation + full action process including startup and failed convention comparison + exact open slope identity + corrected polynomial and matrix verification; exploratory alternatives excluded','preparation_seconds':prep,'action_process_seconds':original_wall,'action_stages':stages,'slope_identity_seconds':correction['seconds'],'corrected_polynomial_verification_seconds':poly_seconds,'matrix_reduction_and_verification_seconds':mat_seconds,'peak_rss_bytes':max(peak,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),'baseline_rerun':False,'AWS_started':False,'mirror_conversion':'A -> A^-1; before reflection Vminus = A*x*U - A^2*Vplus','slides_reused':True}
dump('result.json',result);print(json.dumps(result),flush=True)
