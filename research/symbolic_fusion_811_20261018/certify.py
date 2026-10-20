"""Certify the frozen 8_11 operator after local symbolic U/V completion."""
import json,hashlib,runpy,sys,time
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'twobridge'))
from enhanced_certification import export
from skein_store import Store,digest
from annihilation_checks import implementation_manifest,preserve_sources
from parallel_backend import parallel
from quantum_longitude import FM
from trefoil_pipeline import encode_matrix
from sage.all import matrix
import psutil

def main():
 inputs=json.loads((HERE/'inputs.json').read_text());store=Store(HERE/'certificate.sqlite')
 source={'geometry':inputs['geometry'],'dependencies':{}};identity=None
 for side in ('U','V'):
  p=HERE/'fusion/results'/(side+'_matrix.json');raw=p.read_bytes();receipt=json.loads(p.with_name(p.name+'.receipt.json').read_text())
  if hashlib.sha256(raw).hexdigest()!=receipt['sha256']:raise ValueError('matrix checksum mismatch')
  if identity and identity!=receipt['identity']:raise ValueError('matrix identities differ')
  identity=receipt['identity'];source[side]=json.loads(raw);source['dependencies'][side]=receipt
 engine=runpy.run_path(str(ROOT/'twobridge/certify_knot.sage'));manifest=implementation_manifest()
 design={'schema':'symbolic-811-certificate-v1','geometry':inputs['geometry'],'stored_A':inputs['operator'],
         'matrix_sha256':digest(source),'implementation':manifest,'checker_sha256':engine['ENTRY_HASH']}
 task=digest(design);store.put(task,'input',0,design);preserve_sources(store,task,manifest)
 workers=2 if psutil.virtual_memory().available>=8*2**30 else 1
 previous=store.get(task,'forward',0)
 if previous:E,cal=matrix(FM,previous['matrix']),previous['calibration']
 else:
  print('LONGITUDE_IDENTITIES_STARTED',workers,flush=True)
  with parallel(workers,['exact-checks']):E,cal=engine['forward'](source,'8_11',honest=dict(inputs['honest_J2']),geo=inputs['geometry'])
  store.put(task,'forward',0,{'matrix':encode_matrix(E),'calibration':cal})
 result=store.get(task,'checked_result',0)
 if result is None:
  print('ANNIHILATION_STARTED',flush=True)
  with parallel(workers,['exact-checks']):result=engine['check'](E,inputs['operator'],store,task)
  if not all(result['regularity'].values()):raise ValueError('regularity failed')
  engine['source_barrier'](manifest)
  result.update(design={**design,'calibration':cal},rank=14,matrix_source=source,forward_action=encode_matrix(E))
  store.put(task,'checked_result',0,result)
 export(HERE/'A_certificate.json',result)
 export(HERE/'result.json',{'knot':'8_11','annihilation_certified':True,'residual':result['residual'],'task':task,
                           'Hhat_route_started':False,'optional_replay':False,'AWS_used':False})
 print('ANNIHILATION_CERTIFIED',flush=True)
if __name__=='__main__':main()
