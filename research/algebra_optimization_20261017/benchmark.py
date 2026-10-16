"""Compare saved-matrix algebra, excluding diagram evaluation and optional replay."""
import argparse,gzip,hashlib,json,runpy,sys,time,subprocess,tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'twobridge'))
from skein_store import Store
from parallel_backend import parallel
from quantum_longitude import K,FM
from sage.all import matrix

def main():
 p=argparse.ArgumentParser();p.add_argument('--knots',nargs='+',default=['5_2','6_1']);p.add_argument('--workers',type=int,default=1);p.add_argument('--candidate-first',action='store_true');p.add_argument('--output',type=Path,required=True);a=p.parse_args()
 bundle=json.loads(gzip.decompress((ROOT/'research/cloud_benchmark_20261016/frozen_inputs.json.gz').read_bytes()))
 records=[]
 with tempfile.TemporaryDirectory() as tmp:
  tmp=Path(tmp)
  oldq=tmp/'old_quantum.py';oldq.write_bytes(subprocess.check_output(['git','show','16b7d7c7:twobridge/quantum_longitude.py']))
  old=tmp/'old_certify.sage';old.write_bytes(subprocess.check_output(['git','show','16b7d7c7:twobridge/certify_knot.sage']))
  oq=runpy.run_path(str(oldq));baseline=runpy.run_path(str(old));baseline['forward'].__globals__['semilinear_apply']=oq['semilinear_apply'];baseline['check'].__globals__['semilinear_apply']=oq['semilinear_apply']
  candidate=runpy.run_path(str(ROOT/'twobridge/certify_knot.sage'))
  for knot in a.knots:
   if knot=='6_2':
    folder=ROOT/'research/certification_62_20261015';receipt=json.loads((folder/'A_certificate.json').read_text());source=receipt['matrix_source'];design=receipt['design'];operator=design['stored_A'];honest=dict(design['calibration']['honest_J2']);geo=design['geometry'];handedness=None
   else:
    family=next(f for f in bundle['families'] if f['knot']==knot);source={'U':family['reference_matrices']['U'],'V':family['reference_matrices']['V']};operator=family['operator'];honest=dict(family['honest_J2']);geo=family['geometry'];handedness=family['handedness']
   results=[]
   variants=[('baseline',baseline,1),('candidate',candidate,a.workers)]
   if a.candidate_first:variants.reverse()
   for label,engine,workers in variants:
    print('START',knot,label,flush=True);t=time.perf_counter()
    with parallel(workers,['exact-checks']):E,cal=engine['forward'](source,knot,honest,geo,handedness)
    forward=time.perf_counter()-t;t=time.perf_counter()
    with parallel(workers,['exact-checks']):checked=engine['check'](E,operator,Store(tmp/(knot+label+'.sqlite')),knot+label)
    elapsed=time.perf_counter()-t
    results.append((E,cal,checked));record={'knot':knot,'variant':label,'workers':workers,'forward_seconds':forward,'check_seconds':elapsed,'residual':checked['residual']};records.append(record);print(json.dumps(record),flush=True)
   assert results[0]==results[1],knot+' exact result differs'
   a.output.write_text(json.dumps({'records':records,'exact_equal':True,'baseline_revision':'16b7d7c7','candidate_sources':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in [ROOT/'twobridge/quantum_longitude.py',ROOT/'twobridge/certify_knot.sage']}},indent=2)+'\n')
if __name__=='__main__':main()
