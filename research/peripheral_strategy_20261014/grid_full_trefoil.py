"""Fresh-process full trefoil cost gate for selected marked grid compiler."""
import argparse
import hashlib
import importlib.machinery
import importlib.util
import inspect
import json
from pathlib import Path
import resource
import sys
import tempfile
import time
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'twobridge'))
from grid_cost import layout, cut_profile
import u_laurent_engine as U
from skein_store import Store, digest
from annihilation_checks import implementation_manifest
from sage.all import matrix
from quantum_longitude import K

parser=argparse.ArgumentParser()
parser.add_argument('mode',choices=('original','grid'))
parser.add_argument('--trial',type=int,default=1)
parser.add_argument('--knot',choices=('3_1','4_1'),default='3_1')
args=parser.parse_args()
profiles=[]


def grid_order(edges):
    coordinates,segments=layout(edges)
    candidates=[]
    for axis in (0,1):
        for sign in (1,-1):
            order=sorted(coordinates,key=lambda v:(sign*coordinates[v][axis],coordinates[v][1-axis],v))
            profile=cut_profile(edges,order)
            candidates.append((profile['peak_cut'],profile['cut_area'],order))
    peak,area,order=min(candidates)
    profiles.append({'crossings':len(order),'peak_cut':peak,'cut_area':area})
    return order


source=inspect.getsource(U.compile_diagram)
if args.mode=='grid':
    old_seed='G.level_simplify(edges, iterations=r3)'
    old_order='G.crossing_order(edges, beam_width=beam)'
    assert source.count(old_seed)==source.count(old_order)==1
    adapted=source.replace(old_seed,'G.level_simplify(edges, iterations=r3, seed=2)').replace(old_order,'grid_order(edges)')
    namespace=dict(U.__dict__,grid_order=grid_order)
    exec(adapted,namespace)
    U.compile_diagram=namespace['compile_diagram']
loader=importlib.machinery.SourceFileLoader('categorical_trefoil_cost',str(ROOT/'twobridge/certify_knot.sage'))
module=importlib.util.module_from_spec(importlib.util.spec_from_loader(loader.name,loader))
loader.exec_module(module)
start=time.perf_counter()
geo=module.geometry(args.knot)
with tempfile.TemporaryDirectory(prefix='categorical-grid-full-') as folder:
    store=Store(Path(folder)/'private.sqlite')
    result=module.build(geo,store,implementation_manifest(),backend='merged')
    column_stats={key:store.get(dep['task'],'result',0)['stats']
                  for key,dep in result['dependencies'].items()}
elapsed=time.perf_counter()-start
archive_name={'3_1':'trefoil_quantum_longitude_4d9d84c224bd3b6e.json',
              '4_1':'figure_eight_quantum_longitude_9b113af04bc78243.json'}[args.knot]
archive=json.loads((ROOT/'aj/data'/archive_name).read_text())
for slope in ('U','V'):
    assert matrix(K,result[slope])==matrix(K,archive[slope])
record={'mode':args.mode,'knot':args.knot,'trial':args.trial,'full_build_seconds':elapsed,
        'full_generic_U_V_equal_archived':True,
        'compiler_source_sha256':hashlib.sha256(source.encode()).hexdigest(),
        'adapter':('seed 2 marked R3; best of four grid sweeps' if args.mode=='grid' else 'production compiler'),
        'peak_rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        'profiles':profiles,'column_stats':column_stats,'U':result['U'],'V':result['V'],'slide_rows':result['slide_rows'],
        'private_empty_store':True,'process_cache':'fresh process; no cross-mode cache reuse'}
suffix='' if args.trial==1 else '_trial'+str(args.trial)
stem='grid_full_trefoil' if args.knot=='3_1' else 'grid_full_'+args.knot
path=Path(__file__).with_name(stem+'_'+args.mode+suffix+'.json')
if path.exists():raise FileExistsError(path)
path.write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({k:v for k,v in record.items() if k not in ('U','V','slide_rows')}),flush=True)
