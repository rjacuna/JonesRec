"""Exact stored-A certification from saved symbolic U/V; no diagram evaluation."""
import gzip,hashlib,json,runpy,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'twobridge'))
from skein_store import Store,digest
from annihilation_checks import implementation_manifest,preserve_sources
from parallel_backend import parallel
from enhanced_certification import export
from trefoil_pipeline import encode_matrix
from quantum_longitude import FM
from sage.all import matrix
HERE=Path(__file__).resolve().parent
MATRIX_DIR=ROOT/'research/symbolic_weight_parallel_20261017/resume_63/results'

def read_verified(name):
 raw=(MATRIX_DIR/name).read_bytes();r=json.loads((MATRIX_DIR/(name+'.receipt.json')).read_text())
 if hashlib.sha256(raw).hexdigest()!=r['sha256']:raise ValueError('matrix receipt mismatch '+name)
 return json.loads(raw),r

def main():
 start=time.monotonic();engine=runpy.run_path(str(ROOT/'twobridge/certify_knot.sage'))
 manifest=implementation_manifest();store=Store(HERE/'certificate.sqlite')
 family=json.loads(gzip.decompress((ROOT/'research/r8a_63_20261017/inputs.json.gz').read_bytes()))
 completed,receipt=read_verified('result.json')
 if not completed['complete']:raise ValueError('matrix computation incomplete')
 source={'geometry':family['geometry'],'dependencies':{}}
 for side in ('U','V'):
  source[side],r=read_verified(side+'_matrix.json')
  if r['identity']!=receipt['identity']:raise ValueError('matrix source identity differs')
  source['dependencies'][side]=r
 operator=family['operator'];honest=engine['honest_J2']('6_3')
 design={'schema':'symbolic-stored-A-longitude-v1','geometry':family['geometry'],'matrix_sha256':digest(source),
         'stored_A':operator,'honest_J2':sorted(honest.items()),'implementation':manifest,
         'entry_sha256':engine['ENTRY_HASH'],'driver_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
 task=digest(design);store.put(task,'input',0,design);store.put(task,'matrix_source',0,source)
 store.put(task,'checker_source',0,engine['ENTRY_SOURCE']);store.put(task,'driver_source',0,Path(__file__).read_text())
 preserve_sources(store,task,manifest);export(HERE/'inputs.json',design)
 stages=[]
 print('LONGITUDE_IDENTITIES_STARTED',flush=True);t=time.monotonic()
 cached=store.get(task,'forward_verified',0)
 if cached is None:
  with parallel(2,['exact-checks']):E,cal=engine['forward'](source,'6_3',honest=honest,geo=family['geometry'])
  store.put(task,'forward_verified',0,{'matrix':encode_matrix(E),'calibration':cal})
 else:E,cal=matrix(FM,cached['matrix']),cached['calibration']
 stages.append({'stage':'longitude_identities','seconds':time.monotonic()-t,'reused':cached is not None})
 print('LONGITUDE_IDENTITIES_PASSED',json.dumps(stages[-1]),flush=True)
 export(HERE/'timings.json',stages)
 print('ANNIHILATION_CHECK_STARTED',flush=True);t=time.monotonic()
 checked=store.get(task,'checked_result',0)
 if checked is None:
  with parallel(2,['exact-checks']):checked=engine['check'](E,operator,store,task)
  engine['source_barrier'](manifest)
  checked.update(design={**design,'calibration':cal},rank=E.nrows(),matrix_source=source,forward_action=encode_matrix(E))
  store.put(task,'checked_result',0,checked)
 stages.append({'stage':'annihilation_and_regularity','seconds':time.monotonic()-t})
 export(HERE/'A_certificate.json',checked)
 # Timings are published together only on completion; partial timing is separate.
 export(HERE/'completed_timings.json',stages)
 result={'knot':'6_3','annihilation_certified':checked['stored_A_in_Ann_J'],'residual':checked['residual'],
         'operator_revision':operator['revision'],'rank':E.nrows(),'task':task,'total_seconds':time.monotonic()-start,
         'stages':stages,'optional_replay':False,'Hhat_route_started':False,'AWS_used':False}
 export(HERE/'result.json',result);print('ANNIHILATION_CERTIFIED',json.dumps(result),flush=True)

if __name__=='__main__':main()
