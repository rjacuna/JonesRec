"""Full U/V and exact annihilation benchmark; export replay is opt-in."""
import argparse,contextlib,gzip,hashlib,importlib.machinery,importlib.util,json,os,resource,signal,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'twobridge'))
from sage.all import matrix
from quantum_longitude import K
from skein_store import Store,digest
from enhanced_certification import export
from figure_eight_fused_residual import diagram_record
from annihilation_checks import implementation_manifest
from parallel_backend import parallel,ordered_map
import u_laurent_engine as U
import longitude_laurent_engine as L
import prepare_shared as P

VERSION='frozen-full-benchmark-v2'

KNOTS=('3_1','4_1','5_1','5_2','6_1')

class Ledger:
    def __init__(self,path):self.path=path;self.rows=[]
    def event(self,**row):
        row.update(epoch=time.time(),pid=os.getpid())
        with self.path.open('a') as f:f.write(json.dumps(row,sort_keys=True)+'\n');f.flush();os.fsync(f.fileno())
        print(json.dumps(row,sort_keys=True),flush=True)
    @contextlib.contextmanager
    def stage(self,name,**fields):
        start=time.perf_counter();cpu=time.process_time();self.event(event='stage_started',stage=name,**fields)
        try:yield
        except BaseException as e:
            self.event(event='stage_interrupted',stage=name,seconds=time.perf_counter()-start,error=type(e).__name__,**fields);raise
        else:
            row=dict(stage=name,seconds=time.perf_counter()-start,cpu_seconds=time.process_time()-cpu,**fields)
            self.rows.append(row);self.event(event='stage_completed',**row)


def run_family(family,bundle_hash,directory,workers,replay=False,reuse_workers=False):
    directory.mkdir(parents=True,exist_ok=True);name=family['knot'];ledger=Ledger(directory/'timings.jsonl')
    binding={'bundle':bundle_hash,'runner':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'sources':P.source_identity(),'implementation':implementation_manifest(),'workers':workers,'replay_requested':replay,'reuse_diagram_workers':reuse_workers,'benchmark_version':VERSION}
    export(directory/'input.json.gz',binding)
    result_path=directory/'result.json'
    if result_path.exists():return json.loads(result_path.read_text())
    resumed=(directory/'family.sqlite').exists()
    store=Store(directory/'family.sqlite');loader=importlib.machinery.SourceFileLoader('frozen_certify',str(ROOT/'twobridge/certify_knot.sage'))
    module=importlib.util.module_from_spec(importlib.util.spec_from_loader(loader.name,loader));loader.exec_module(module)
    by_geometry={digest(row['baseline']['design']['geometry']):row for row in family['plans']}
    by_spec={digest(row['spec']):row for row in family['plans']}
    total_start=time.perf_counter();collect_seconds=0.;phase_collect=0.;phase_start=time.perf_counter();phase='U'
    def compile_saved(curves,store=None,r3=0,beam=1000):
        row=by_geometry.get(digest(diagram_record(curves)))
        if row is None:raise ValueError('required input absent from frozen plans; search is forbidden')
        spec=row['spec'];key=digest({'frozen_bundle':bundle_hash,'spec':spec})
        if store:store.put(key,'diagram',0,spec)
        return spec,key
    def evaluate_saved(spec,store,task,**ignored):
        row=by_spec[digest(spec)];label=f"{row['side']}:{row['power']}"
        # Each parallel item already has a separate checkpoint store through Store routing.
        output,stats=P.evaluate(spec,store,sources=binding['sources'],checkpoint_interval=10,
            progress=lambda e:print(json.dumps(dict(e,knot=name,input=label)),flush=True))
        if row.get('expected_polynomial') is not None and U.encode(output)!=row['expected_polynomial']:
            raise ValueError('saved polynomial mismatch: '+label)
        store.put(task,'result',0,{'polynomial':stats['polynomial'],'prepared_task':stats['task'],
            'packed_updates':stats['packed_updates'],'template_updates':stats['template_updates']})
        return output,stats
    def timed_map(stage,function,items,key=None,*,pool=None):
        nonlocal collect_seconds,phase_collect
        items=list(items)
        if not items:return []
        if stage not in ('columns','slides'):return ordered_map(stage,function,items,key=key,pool=pool)
        start=time.perf_counter()
        with ledger.stage('diagram_evaluation',slope=phase,kind=stage,inputs=len(items)):
            value=ordered_map(stage,function,items,key=key,pool=pool)
        elapsed=time.perf_counter()-start;collect_seconds+=elapsed;phase_collect+=elapsed
        return value
    def publish_u(store,task,geo,value,framing,dependencies):
        nonlocal phase,phase_start,phase_collect
        elapsed=time.perf_counter()-phase_start-phase_collect
        ledger.rows.append({'stage':'matrix_construction','slope':'U','seconds':max(0.,elapsed)})
        ledger.event(event='stage_completed',stage='matrix_construction',slope='U',seconds=max(0.,elapsed))
        record={'matrix':value,'framing':framing,'dependencies':dependencies,'geometry':geo,'rank':len(value),'design_sha256':task}
        with ledger.stage('matrix_publication',slope='U'):
            store.put(task,'slope_matrix','U',record);export(directory/'U.json.gz',record)
            store.put(task,'U_publication',0,{'matrix_sha256':digest(record),'path':str(directory/'U.json.gz')})
        phase='V';phase_start=time.perf_counter();phase_collect=0.
    original_compile,original_evaluate=U.compile_diagram,L.evaluate
    U.compile_diagram,L.evaluate=compile_saved,evaluate_saved
    module.ordered_map=timed_map;module.publish_u_matrix=publish_u
    try:
        with parallel(workers,stages=['columns','slides']):
            source=module.build(family['geometry'],store,binding['implementation'],backend='merged',reuse_workers=reuse_workers)
        elapsed=time.perf_counter()-phase_start-phase_collect
        ledger.rows.append({'stage':'matrix_construction','slope':'V','seconds':max(0.,elapsed)})
        ledger.event(event='stage_completed',stage='matrix_construction',slope='V',seconds=max(0.,elapsed))
    finally:U.compile_diagram,L.evaluate=original_compile,original_evaluate
    with ledger.stage('matrix_publication',slope='V'):
        if not (directory/'U.json.gz').exists():raise ValueError('U must be published before V')
        export(directory/'V.json.gz',{'matrix':source['V'],'framing':source['framings']['V']})
        export(directory/'matrices.json.gz',source)
    with ledger.stage('reference_matrix_validation'):
        for side in ('U','V'):
            if matrix(K,source[side])!=matrix(K,family['reference_matrices'][side]):raise ValueError('matrix differs from independent archive: '+side)
    with ledger.stage('longitude_identities'),parallel(workers,['exact-checks']):
        E,cal=module.forward(source,name,honest=dict(family['honest_J2']),geo=family['geometry'],handedness=family['handedness'])
    if module.encode_matrix(E)!=family['reference_forward']:raise ValueError('forward action differs from independent archive')
    design={'schema':'automatic-stored-A-longitude-certificate-v1','geometry':family['geometry'],
            'matrix_sha256':digest(source),'stored_A':family['operator'],'calibration':cal,'implementation':binding['implementation']}
    key=digest(design);checked=store.get(key,'checked_result',0)
    with ledger.stage('annihilation',reused=checked is not None),parallel(workers,['exact-checks']):
        if checked is None:
            checked=module.check(E,family['operator'],store,key)
            checked.update(design=design,rank=family['rank'],matrix_source=source,forward_action=module.encode_matrix(E))
            store.put(key,'checked_result',0,checked)
        export(directory/'A_certificate.json',checked)
    if replay:
        with ledger.stage('independent_replay'):
            module.verify_export(str(directory/'A_certificate.json'),Store(directory/'replay.sqlite'))
    result={'schema':'frozen-full-benchmark-result-v2','independent_replay':replay,'knot':name,'workers':workers,'U_V_complete':True,
        'annihilation_certified':True,'residual':checked['residual'],'Hhat_route_started':False,'resumed_attempt':resumed,
        'total_attempt_seconds':time.perf_counter()-total_start,'peak_parent_rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*(1 if sys.platform=='darwin' else 1024),
        'stages':ledger.rows,'input_binding':binding}
    export(result_path,result);ledger.event(event='knot_complete',knot=name,seconds=result['total_attempt_seconds'])
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--inputs',type=Path,required=True)
    parser.add_argument('--directory',type=Path,required=True);parser.add_argument('--workers',type=int,default=16)
    parser.add_argument('--only',choices=KNOTS)
    parser.add_argument('--reuse-diagram-workers',action='store_true',help='reuse a fixed dispatcher across columns and slides')
    parser.add_argument('--replay',action='store_true',help='independently recheck the exported certificate after certification')
    args=parser.parse_args()
    if args.workers<1:raise ValueError('positive worker count required')
    bundle=json.loads(gzip.decompress(args.inputs.read_bytes()))
    if bundle['knots']!=list(KNOTS) or bundle['new_plan_search_allowed'] or bundle['Hhat_allowed']:raise ValueError('invalid frozen workload')
    signal.signal(signal.SIGTERM,lambda *_:sys.exit(143))
    args.directory.mkdir(parents=True,exist_ok=True);results=[]
    for family in bundle['families']:
        if args.only and family['knot']!=args.only:continue
        results.append(run_family(family,digest(bundle),args.directory/family['knot'],args.workers,replay=args.replay,reuse_workers=args.reuse_diagram_workers))
    export(args.directory/'summary.json',{'knots':[r['knot'] for r in results],'results':results,'completed':True})

if __name__=='__main__':main()
