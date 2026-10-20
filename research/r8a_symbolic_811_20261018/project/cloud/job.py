"""Portable structural-checkpoint resume; use the host's independent task width."""
import sys,json,hashlib,os,time,runpy
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];CODE=ROOT/'twobridge/symbolic_fusion_runtime'
sys.path[:0]=[str(CODE),str(ROOT/'twobridge')]
import checkpoints as C
from resources import source_pin
import run as R
from sage.env import SAGE_VERSION
from skein_store import Store,digest
from trefoil_pipeline import encode_matrix
from parallel_backend import parallel
from annihilation_checks import implementation_manifest,preserve_sources

def migrate():
 source=Path('/data/import');target=Path('/data/run');target.mkdir(exist_ok=True)
 old=json.loads((source/'checkpoint/identity.json').read_text())
 if old['schema']!='fusion-runtime-v2' or old['runtime']['sage']!=SAGE_VERSION:raise ValueError('unsupported checkpoint runtime')
 C.atomic(target/'design.json',(source/'design.json').read_bytes())
 new=source_pin(CODE/'run.py',[CODE,ROOT/'twobridge'],[target/'design.json'])
 if set(old['inputs'].values())!=set(new['inputs'].values()):raise ValueError('changed checkpoint inputs')
 changes=[]
 for name,sha in old['sources'].items():
  archived=source/'source'/(sha+'-'+Path(name).name)
  if C.digest_file(archived)!=sha:raise ValueError('original source snapshot mismatch')
  relative=name.split('/Projects/JonesRec/',1)[1];path=ROOT/relative
  if C.digest_file(path)!=sha:
   if relative not in ('twobridge/symbolic_fusion_runtime/run.py','twobridge/symbolic_fusion_runtime/weight_batches.py'):
    raise ValueError('unexpected mathematical source change: '+relative)
   changes.append(relative)
 R.freeze_sources(new,target/'source')
 a=C.Store(source/'checkpoint',old);b=C.Store(target/'checkpoints',new)
 try:
  phases=[]
  for p in sorted((source/'checkpoint').glob('*.head.json')):
   head=json.loads(p.read_text());a._verify(head)
   if b._head(p.name[:-10]).exists():continue
   for chunk in head['chunks']:
    src=source/'checkpoint'/chunk['file'];dst=b.path/chunk['file']
    if not dst.exists():os.link(src,dst)
   head['identity']=b.identity;head['meta']['portable_migration']={'source_identity':a.identity,'source_runtime':old['runtime']}
   head.pop('manifest_sha256');head['manifest_sha256']=hashlib.sha256(C.canonical(head)).hexdigest()
   b._verify_manifest(head);C.atomic(b._head(p.name[:-10]),C.canonical(head))
   phases.append({'phase':p.name[:-10],'index':head['meta']['index'],'states':head['rows']})
  C.atomic(target/'migration.json',C.canonical({'schema':'verified-structural-portable-v1','source_runtime':old['runtime'],
    'target_runtime':new['runtime'],'changes':changes,'phases':phases,'old_identity':a.identity,'new_identity':b.identity}))
 finally:a.close();b.close()
 print('CHECKPOINT_MIGRATED',json.dumps(phases),flush=True)
 return target

def certify(target,workers):
 inputs=json.loads(Path('/data/import/inputs.json').read_text());source={'geometry':inputs['geometry'],'dependencies':{}}
 identity=None
 for side in ('U','V'):
  p=target/'results'/(side+'_matrix.json');r=json.loads(p.with_name(p.name+'.receipt.json').read_text())
  if C.digest_file(p)!=r['sha256']:raise ValueError('matrix checksum mismatch')
  if identity and identity!=r['identity']:raise ValueError('matrix identity mismatch')
  identity=r['identity'];source[side]=json.loads(p.read_text());source['dependencies'][side]=r
 engine=runpy.run_path(str(ROOT/'twobridge/certify_knot.sage'));manifest=implementation_manifest()
 design={'schema':'cloud-symbolic-811-A-v1','geometry':inputs['geometry'],'matrix_sha256':digest(source),
         'stored_A':inputs['operator'],'implementation':manifest,'checker_sha256':engine['ENTRY_HASH']}
 task=digest(design);store=Store(target/'certificate.sqlite');store.put(task,'input',0,design);preserve_sources(store,task,manifest)
 print('LONGITUDE_IDENTITIES_STARTED',flush=True)
 with parallel(workers,['exact-checks']):
  E,cal=engine['forward'](source,'8_11',honest=dict(inputs['honest_J2']),geo=inputs['geometry'])
  checked=engine['check'](E,inputs['operator'],store,task)
 if not all(checked['regularity'].values()):raise ValueError('regularity failed')
 engine['source_barrier'](manifest)
 checked.update(design={**design,'calibration':cal},rank=14,matrix_source=source,forward_action=encode_matrix(E))
 C.atomic(target/'A_certificate.json',C.canonical(checked))
 C.atomic(target/'result.json',C.canonical({'annihilation_certified':True,'knot':'8_11','residual':checked['residual'],
    'task':task,'optional_replay':False,'Hhat_route_started':False}))
 print('ANNIHILATION_CERTIFIED',flush=True)

if __name__=='__main__':
 workers=len(os.sched_getaffinity(0));print('CLOUD_WORKERS',workers,flush=True)
 target=migrate()
 R.execute(target/'design.json',target,workers=workers,threshold=128,interval=480,reserve=16*2**30,ceiling=216*2**30,
           half_first=True,task_cache=False,transport='native',parallel_stage='all',reuse_prefixes=True)
 certify(target,workers)
