import sys,time,json,gzip,hashlib,resource,os
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE),str(ROOT/'twobridge')]
from sage.all import matrix,vector,PolynomialRing,QQ
from quantum_longitude import K,t,x,Y,SlideReducer
from direct_action import derive
start=time.perf_counter();stages=[];out=HERE/'measured';out.mkdir(exist_ok=True)
def dump(name,obj):
 with (out/name).open('x') as f:json.dump(obj,f,indent=2,sort_keys=True);f.flush();os.fsync(f.fileno())
def stage(name,st):
 r={'stage':name,'seconds':time.perf_counter()-st};stages.append(r);print(json.dumps(r),flush=True)
st=time.perf_counter();base,R,P,chi,T=derive(8);stage('direct_action_and_exact_root_charpoly_verification',st)
dump('action.json',{'exterior_strands':8,'dimension':9,'coefficient_ring':str(R),'chi':[str(c) for c in chi],'matrix':[[str(c) for c in row] for row in T.rows()],'boundary_states_constructed':0,'roots_exactly_verified':9})
st=time.perf_counter()
cachepath=ROOT/'research/compressed_annular_action_62_20261017/reverse/initial_states.json'
cache=json.loads(cachepath.read_text())
# These are already contracted moments, NOT raw boundary-state tensors.
def add(p,e,b,bp,d,c):
 key=e,b,bp,d;p[key]=p.get(key,0)+c
moments={s:[] for s in ('U','V')}
for j in range(9):
 moments['U'].append({(-e,b,bp,d):c for e,b,bp,d,c in cache['U'][j]})
 p={}
 for e,b,bp,d,c in cache['U'][j]:add(p,-e-1,b+1,bp,d,c)
 for e,b,bp,d,c in cache['V'][j]:add(p,-e-2,b,bp,d,-c)
 moments['V'].append({m:c for m,c in p.items() if c})
# A -> t and the generic two boundary variables remain symbolic.
def formal(p):return Y(sum(c*K(t)**a*K(x)**(b+bp)*Y.gen()**d for (a,b,bp,d),c in p.items()))
states={s:vector(Y,[formal(p) for p in rows]) for s,rows in moments.items()}
# Embed the universal companion coefficients into the actual coefficient ring.
coeff=[Y(sum(K(c(t))*Y.gen()**i for i,c in enumerate(v))) for v in chi.list()]
stage('load_convert_certified_projected_cache',st)
st=time.perf_counter();generated={}
for s,v in states.items():
 vals=[]
 for j in range(11):
  vals.append(v[0]);v=vector(Y,list(v[1:])+[-sum(c*z for c,z in zip(coeff[:-1],v))])
 generated[s]=vals
stage('generate_11_columns_each_side',st)
st=time.perf_counter()
refs=json.loads(gzip.decompress((ROOT/'research/certification_62_20261015/prepared_inputs.json.gz').read_bytes()))
for s in ('U','V'):
 for j in range(6):
  p={tuple(v[:4]):v[4] for v in next(r for r in refs if r['label']==f'{s}:{j}')['result']['polynomial']}
  assert generated[s][j]==formal(p),(s,j)
slides={(r['label'].split(':')[0],int(r['label'].split(':')[1])):formal({tuple(v[:4]):v[4] for v in r['result']['polynomial']}) for r in refs if r['label'].split(':')[0] in ('left','right')}
reducer=SlideReducer(6,{6+j:slides['right',j]-slides['left',j] for j in range(10)})
family=json.loads((ROOT/'research/certification_62_20261015/matrices.json').read_text())
for s in ('U','V'):
 actual=reducer.columns(generated[s][:6])*(-K(t)**3)**(-family['framings'][s]);assert actual==matrix(K,family[s])
 dump(s+'_matrix.json',[[str(c) for c in row] for row in actual.rows()])
stage('exact_12_polynomial_and_72_matrix_entry_verification',st)
dump('generated.json',{s:[str(v) for v in rows] for s,rows in generated.items()})
result={'complete':True,'seconds':time.perf_counter()-start,'stages':stages,'peak_rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'boundary_states_constructed':0,'boundary_tensors_loaded':False,'projected_cache_reused':True,'cold_projection_solved':False,'projection_cache_sha256':hashlib.sha256(cachepath.read_bytes()).hexdigest(),'exact_generic_polynomials_checked':12,'exact_matrix_entries_checked':72,'generated_columns_per_side':11,'baseline_rerun':False,'aws_used':False}
dump('result.json',result);print(json.dumps(result),flush=True)
