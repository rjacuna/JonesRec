"""Cold nine-coordinate fusion reconstruction; never evaluates planar matchings."""
import sys,json,gzip,time,os,resource,multiprocessing
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path[:0]=[str(HERE),str(ROOT/'twobridge'),str(ROOT/'research/direct_insertion_action_62_20261017')]
from fusion_worker import evaluate

def dump(path,obj):
 with path.open('x') as f:json.dump(obj,f,sort_keys=True);f.flush();os.fsync(f.fileno())

def main():
 from sage.all import ZZ,matrix
 from fusion_tangle import KL
 from u_support import nodes,interpolate,eigenvalue
 from quantum_longitude import K,t,x,Y,SlideReducer
 from direct_action import derive
 started=time.perf_counter();stages=[];out=HERE/'cold';out.mkdir(exist_ok=False);points=out/'points';points.mkdir()
 def stage(name,st):
  row={'stage':name,'seconds':time.perf_counter()-st};stages.append(row);print(json.dumps(row),flush=True)
 prep=json.loads((HERE/'design.json').read_text());designs=prep['designs']
 # Design construction was freshly measured by prepare.py and is charged below.
 st=time.perf_counter();_,_,_,chi,action=derive(8);dump(out/'action.json',{'chi':[str(v) for v in chi]});stage('direct_action',st)
 tasks=[(s,a,b,d,str(points)) for s,d in designs.items() for a,b in d['nodes']]
 # Costly colors are sent first. Each task computes every insertion moment.
 tasks.sort(key=lambda task:(task[1]+task[2],task[1]),reverse=True)
 peak=0;worker_peak=0;st=time.perf_counter();completed=0
 with multiprocessing.get_context('spawn').Pool(4) as pool:
  for record in pool.imap_unordered(evaluate,tasks,chunksize=1):
   completed+=1;peak=max(peak,record['peak_fusion_states']);worker_peak=max(worker_peak,record['peak_worker_rss_bytes'])
   print(json.dumps(dict(record,completed=completed,total=len(tasks),elapsed=time.perf_counter()-started)),flush=True)
 stage('all_fresh_fusion_nodes',st)
 outputs={};st=time.perf_counter()
 for side,d in designs.items():
  values={j:{} for j in range(9)};bounds={int(j):bd for j,bd in d['bounds'].items()};allowed={j:set(nodes(bd)) for j,bd in bounds.items()}
  for a,b in d['nodes']:
   row=json.loads((points/f'{side}_{a}_{b}.json').read_text());channels={k:KL.R(c) for k,c in row['channels']}
   for j in range(9):
    if (a,b) in allowed[j]:values[j][a,b]=sum(c*eigenvalue(k)**j for k,c in channels.items())/eigenvalue(a)**d['parity']
  for j in range(9):
   sj=time.perf_counter();p=interpolate(values[j],bounds[j]);raw={}
   for (ix,iy),c in p.dict().items():
    den=c.denominator().dict();assert len(den)==1,'non-Laurent reconstruction'
    exponent,co=next(iter(den.items()))
    for power,v in c.numerator().dict().items():
     n=ZZ(v/co)
     if n:raw[int(power-exponent),2*int(ix)+d['parity'],0,int(iy)]=int(n)
   outputs[side,j]=raw;dump(out/f'{side}_{j}.json',[[*m,c] for m,c in sorted(raw.items())])
   print(json.dumps({'interpolated':f'{side}:{j}','seconds':time.perf_counter()-sj,'terms':len(raw)}),flush=True)
 stage('exact_generic_reconstruction_and_replay',st)
 st=time.perf_counter()
 def to_y(p):return Y(sum(c*K(t)**a*K(x)**(b+bp)*Y.gen()**d for (a,b,bp,d),c in p.items()))
 refs=json.loads(gzip.decompress((ROOT/'research/certification_62_20261015/prepared_inputs.json.gz').read_bytes()))
 for side in ('U','V'):
  for j in range(6):
   ref=next(r for r in refs if r['label']==f'{side}:{j}')['result']['polynomial'];assert outputs[side,j]=={tuple(v[:4]):v[4] for v in ref},(side,j)
 slides={(r['label'].split(':')[0],int(r['label'].split(':')[1])):to_y({tuple(v[:4]):v[4] for v in r['result']['polynomial']}) for r in refs if r['label'].split(':')[0] in ('left','right')}
 reducer=SlideReducer(6,{6+j:slides['right',j]-slides['left',j] for j in range(10)})
 family=json.loads((ROOT/'research/certification_62_20261015/matrices.json').read_text())
 for side in ('U','V'):
  actual=reducer.columns([to_y(outputs[side,j]) for j in range(6)])*(-K(t)**3)**(-family['framings'][side]);assert actual==matrix(K,family[side]);dump(out/f'{side}_matrix.json',[[str(v) for v in row] for row in actual.rows()])
 stage('exact_U_V_polynomial_and_matrix_verification',st)
 result={'complete':True,'seconds_including_fresh_preparation':time.perf_counter()-started+prep['seconds'],'preparation_seconds':prep['seconds'],'stages':stages,'peak_fusion_states':peak,'peak_worker_rss_bytes':worker_peak,'peak_parent_rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'workers':4,'nodes':len(tasks),'historical_computed_inputs_reused':False,'planar_boundary_states_constructed':0,'baseline_rerun':False,'aws_used':False,'exact_generic_polynomials_checked':12,'exact_matrix_entries_checked':72}
 dump(out/'result.json',result);print(json.dumps(result),flush=True)
if __name__=='__main__':main()
