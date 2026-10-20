"""Cold U/V benchmark: fresh geometry, tensors, moments; no historical state cache."""
import sys,json,gzip,time,resource,os,hashlib
from pathlib import Path
from fractions import Fraction
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path[:0]=[str(HERE),str(ROOT/'twobridge'),str(ROOT/'research/direct_insertion_action_62_20261017'),str(ROOT/'research/compressed_annular_action_62_20261017')]
from sage.all import matrix
from quantum_longitude import K,t,x,Y,SlideReducer
from packed_projection import A,C,K as PACK,pack,PackedAction,GroupedProjection
from packed_piece import evaluate_piece
import thin_geometry as G
from direct_action import derive
from punctured_fusion import compile_morse
from le_geometry import peripheral
OUT=HERE/'cold';OUT.mkdir(exist_ok=True)
start=time.perf_counter();stages=[]
def dump(name,value):
 with (OUT/name).open('x') as f:json.dump(value,f,sort_keys=True);f.flush();os.fsync(f.fileno())
def stage(name,st):
 row={'stage':name,'seconds':time.perf_counter()-st};stages.append(row);print(json.dumps(row),flush=True)
def encoded(p):return [[*m,c] for m,c in sorted(p.items())]
def ypoly(p):return Y(sum(c*K(t)**a*K(x)**(b+bp)*Y.gen()**d for (a,b,bp,d),c in p.items()))
st=time.perf_counter();parts={};geometries={};cuts=[]
for side,slope in [('U',0),('V',-1)]:
 parts[side],n,geometries[side]=G.split(slope)
 diagram=compile_morse([peripheral(11,7,slope)[0]],horizontal_shear=Fraction(10),loop_slice=Fraction(1,2))
 colors=('a','a')
 for kind,*args in diagram['instructions']:
  if kind=='cup':p=args[0];colors=colors[:p]+(1,1)+colors[p:]
  elif kind=='cap':p=args[0];colors=colors[:p]+colors[p+2:]
  elif kind=='crossing':p=args[0]-1;colors=colors[:p]+(colors[p+1],colors[p])+colors[p+2:]
  else:
   p,size=args;outside=colors[:p]+colors[p+size:];assert outside==(1,)*8;cuts.append(len(outside));break
 assert n==16
assert cuts==[8,8]
for piece in ('outer','annulus'):assert A.kernel_identity(parts['U'][piece])==A.kernel_identity(parts['V'][piece])
dump('geometry.json',geometries);stage('fresh_geometry_and_cut_proof',st)
st=time.perf_counter();_,_,_,chi,T=derive(cuts[0]);dump('action.json',{'dimension':9,'chi':[str(v) for v in chi]});stage('direct_action_and_root_verification',st)
st=time.perf_counter();inners={s:evaluate_piece(parts[s]['inner'])[0] for s in ('U','V')}
outer,stats=evaluate_piece(parts['U']['outer']);state={k:pack(p) for k,p in outer.items()};del outer
stage('fresh_inner_and_outer_contractions',st)
project=GroupedProjection(inners,n);action=PackedAction(parts['U']['annulus'],n);moments={s:[] for s in inners};peak_states=len(state)
for j in range(9):
 st=time.perf_counter();result=project.apply(state)
 for s,p in result.items():moments[s].append({(-a,b,bp,d):c for (a,b,bp,d),c in p.items()})
 dump(f'moment_{j}.json',{s:encoded(rows[j]) for s,rows in moments.items()})
 stage(f'project_moment_{j}',st)
 print(json.dumps({'moment':j,'states':len(state),'closure_signature_groups':len(project.factors),'elapsed':time.perf_counter()-start}),flush=True)
 if j<8:
  st=time.perf_counter();state=action.apply(state);peak_states=max(peak_states,len(state));stage(f'fresh_observable_step_{j+1}',st)
del state,project,inners
st=time.perf_counter();co=C.relation() if False else None
# Independent direct companion coefficients, reflected convention is unchanged.
coeff=[Y(sum(K(c(t))*Y.gen()**i for i,c in enumerate(v))) for v in chi.list()]
outputs={s:[ypoly(p) for p in rows] for s,rows in moments.items()}
for s in outputs:
 outputs[s].append(-sum(c*v for c,v in zip(coeff[:-1],outputs[s][:9])))
stage('generate_additional_column_from_direct_action',st)
st=time.perf_counter();refs=json.loads(gzip.decompress((ROOT/'research/certification_62_20261015/prepared_inputs.json.gz').read_bytes()))
for s in ('U','V'):
 for j in range(6):
  ref=next(r for r in refs if r['label']==f'{s}:{j}')['result']['polynomial'];assert moments[s][j]=={tuple(v[:4]):v[4] for v in ref},(s,j)
# Saved handle-slide relations are common algebraic inputs, not reused U/V state.
slides={(r['label'].split(':')[0],int(r['label'].split(':')[1])):ypoly({tuple(v[:4]):v[4] for v in r['result']['polynomial']}) for r in refs if r['label'].split(':')[0] in ('left','right')}
reducer=SlideReducer(6,{6+j:slides['right',j]-slides['left',j] for j in range(10)})
family=json.loads((ROOT/'research/certification_62_20261015/matrices.json').read_text())
for s in ('U','V'):
 actual=reducer.columns(outputs[s][:6])*(-K(t)**3)**(-family['framings'][s]);assert actual==matrix(K,family[s])
 dump(s+'_matrix.json',[[str(v) for v in row] for row in actual.rows()])
stage('exact_polynomial_matrix_verification',st)
dump('generated.json',{s:[str(v) for v in rows] for s,rows in outputs.items()})
result={'complete':True,'seconds':time.perf_counter()-start,'stages':stages,'peak_rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'peak_boundary_states':peak_states,'reused_historical_UV_states':False,'reused_historical_geometry':False,'saved_slide_relations_used':True,'baseline_rerun':False,'aws_used':False,'exact_generic_polynomials_checked':12,'exact_matrix_entries_checked':72,'cold_projection':True}
dump('result.json',result);print(json.dumps(result),flush=True)
