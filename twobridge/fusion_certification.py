"""Public symbolic-fusion U/V construction and direct annihilation certification.

The isolated runtime keeps x,y symbolic, checkpoints immutable frontiers, and
publishes U before V. Geometric identification remains a trusted input.
"""
import gzip,hashlib,json,os,runpy,subprocess,sys,time
from fractions import Fraction
from pathlib import Path
from trefoil_pipeline import ROOT,encode_matrix
from enhanced_certification import export
from skein_store import Store,digest
from annihilation_checks import implementation_manifest,preserve_sources
from parallel_backend import parallel

VERSION='symbolic-fusion-certification-v1.1.1'
CATALOG=ROOT/'twobridge/data/symbolic_fusion'
RUNTIME=ROOT/'twobridge/symbolic_fusion_runtime'


def runtime_design(design):
    """Lower geometric cup annotations to the single-colored runtime syntax.

    compile_morse retains a component index on cups. These designs contain
    exactly one curve, so only component zero may be erased. Do not silently
    reinterpret multi-component color data.
    """
    import copy
    result=copy.deepcopy(design)
    for data in result['designs'].values():
        events=[]
        for event in data['diagram']['instructions']:
            if event[0]=='cup' and len(event)==3:
                if type(event[2]) is not int or event[2]!=0:
                    raise ValueError('symbolic fusion requires a single cup component')
                event=event[:2]
            events.append(event)
        data['diagram']['instructions']=events
    return result


def prepared_design(name,geometry,*,enhance=True,construction="default",projection="first"):
    """Validate source geometry before lowering either input route to runtime syntax."""
    if construction=="section24":
        from production_geometry import ProductionGeometry
        from section24 import prepare as prepare_section24
        shared=ProductionGeometry.construct(*geometry["presentation"])
        if projection not in ("first","shortest"):raise ValueError("Unknown projection selection")
        design=prepare_section24(shared,shortest=projection=="shortest")
        return design,{"knot":name,"geometry":geometry,"origin":{"kind":"section24",
                    "projection_search":design["projection_search"]}},shared.witness()
    if construction!="default": raise ValueError("Unknown peripheral construction")
    if enhance:
        from production_geometry import ProductionGeometry
        from peripheral_cutouts import cached_family
        shared=ProductionGeometry.construct(*geometry['presentation'])
        design=cached_family(shared)
        origin={'kind':'enhanced-shared-peripheral-family',
                'geometry':geometry,'enhancement':design['family_enhancement']}
        return design,{'knot':name,'geometry':geometry,'origin':origin},shared.witness()
    witness=None
    catalog=CATALOG/(name+'.json')
    if catalog.exists():
        design=json.loads(catalog.read_text())
        binding=json.loads((CATALOG/'catalog.json').read_text())[name]
        if geometry['presentation'] not in [binding['presentation'],*binding.get('identified_presentations',[])]:raise ValueError('catalog peripheral presentation mismatch')
        if hashlib.sha256(catalog.read_bytes()).hexdigest()!=binding['sha256']:raise ValueError('catalog digest mismatch')
        if design['rank']!=(geometry['presentation'][0]+1)//2:raise ValueError('catalog geometry rank mismatch')
        origin={'kind':'validated-presentation','file':str(catalog.relative_to(ROOT)),
                'sha256':hashlib.sha256(catalog.read_bytes()).hexdigest(),'construction_binding':binding}
    else:
        from production_geometry import ProductionGeometry
        p,b=geometry['presentation']
        shared=ProductionGeometry.construct(p,b)
        design=shared.compile_sources()
        witness=shared.witness()
        origin={'kind':'compiled-peripheral','geometry':geometry}
    original=digest(design)
    design=runtime_design(design)
    origin['runtime_lowering']={'schema':'single-component-cup-v1',
                              'source_design_sha256':original,'runtime_design_sha256':digest(design)}
    return design,{'knot':name,'geometry':geometry,'origin':origin},witness


def publish_design(path,design,presentation,witness):
    path=Path(path)
    if witness is not None:export(path/'source_geometry.json',witness)
    export(path/'design.json',design)
    export(path/'presentation.json',presentation)


def prepare(name,geometry,path):
    """Publish a validated, runtime-ready presentation."""
    design,presentation,witness=prepared_design(name,geometry,construction="section24")
    publish_design(path,design,presentation,witness)
    return design


def construct(name,directory,geometry,workers=2,through='V',uv_backend='resident',construction='section24',projection='first'):
    directory=Path(directory).resolve();directory.mkdir(parents=True,exist_ok=True)
    if workers<1:raise ValueError('workers must be positive')
    if uv_backend not in ('resident','central'):raise ValueError('unknown fusion evaluator')
    design,presentation,witness=prepared_design(name,geometry,construction=construction,projection=projection)
    from symbolic_fusion_runtime.resources import source_pin
    sources=source_pin(RUNTIME/'optimized.py',[RUNTIME,ROOT/'twobridge'],[])
    # Corrected inputs/code must not overwrite or restore a previous run's
    # immutable artifacts. Identical calls retain the same resumable namespace.
    identity=digest({'design':design,'sources':sources,'workers':workers,'backend':uv_backend})
    directory=directory/'runs'/identity[:24]
    directory.mkdir(parents=True,exist_ok=True)
    publish_design(directory,design,presentation,witness)
    command=['sage','-python',str(RUNTIME/'optimized.py'),'--design',str(directory/'design.json'),
             '--out',str(directory),'--workers',str(workers),'--half-first','--through',through,'--backend',uv_backend]
    if construction=='section24':command.append('--algebraic-meridian')
    print('SYMBOLIC_FUSION_STARTED',name,directory,flush=True)
    with (directory/'run.log').open('ab') as log:
        try:
            subprocess.run(command,check=True,stdout=log,stderr=subprocess.STDOUT,
                           env={**os.environ,'OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1'})
        except subprocess.CalledProcessError as exc:
            raise RuntimeError(f'Symbolic fusion failed; see {directory / "run.log"}') from exc
    result={'geometry':geometry,'dependencies':{}}
    identity=None
    for side in ('U',) if through=='U' else ('U','V'):
        path=directory/'results'/(side+'_matrix.json');raw=path.read_bytes()
        receipt=json.loads(path.with_name(path.name+'.receipt.json').read_text())
        if hashlib.sha256(raw).hexdigest()!=receipt['sha256']:raise ValueError('matrix checksum mismatch')
        if identity is not None and receipt['identity']!=identity:raise ValueError('matrix identities differ')
        identity=receipt['identity'];result[side]=json.loads(raw);result['dependencies'][side]=receipt
        if len(result[side])!=design['rank'] or any(len(row)!=design['rank'] for row in result[side]):
            raise ValueError('matrix dimensions differ from presentation')
    return result


def run(name,directory,through='A',replay=False,workers=2,uv_backend='resident'):
    """Complete direct certification, retaining the packed implementation as an option."""
    directory=Path(directory).resolve();directory.mkdir(parents=True,exist_ok=True)
    engine=runpy.run_path(str(ROOT/'twobridge/certify_knot.sage'))
    geometry_path=directory/'geometry.json'
    geo=json.loads(geometry_path.read_text()) if geometry_path.exists() else engine['geometry'](name)
    export(geometry_path,geo)
    source=construct(name,directory/'fusion',geo,workers,'U' if through=='U' else 'V',uv_backend)
    for side in ('U','V'):
        if side in source:export(directory/(side+'.json.gz'),{'matrix':source[side],'dependencies':source['dependencies'][side]})
    if through in ('U','V'):return source
    result_path=directory/'result.json'
    manifest=implementation_manifest();operator=engine['stored_operator'](name,'A');honest=engine['honest_J2'](name)
    design={'schema':VERSION,'geometry':geo,'stored_A':operator,'matrix_sha256':digest(source),
            'honest_J2':sorted(honest.items()),'implementation':manifest,'checker_sha256':engine['ENTRY_HASH']}
    task=digest(design);store=Store(directory/'certificate.sqlite')
    store.put(task,'input',0,design);preserve_sources(store,task,manifest)
    previous=store.get(task,'checked_result',0)
    if previous is not None:
        certificate=previous
    else:
        with parallel(workers,['exact-checks']):
            E,cal=engine['forward'](source,name,honest=honest,geo=geo)
            certificate=engine['check'](E,operator,store,task)
        if not all(certificate['regularity'].values()):raise ValueError('regularity check failed')
        engine['source_barrier'](manifest)
        certificate.update(design={**design,'calibration':cal},rank=E.nrows(),matrix_source=source,forward_action=encode_matrix(E))
        store.put(task,'checked_result',0,certificate)
    export(directory/'A_certificate.json',certificate)
    if replay:engine['verify_export'](str(directory/'A_certificate.json'),store)
    result={'version':VERSION,'knot':name,'U_V_complete':True,'A_revision':operator['revision'],
            'exact_residual':certificate['residual'],'Hhat_route_started':False,'task':task}
    export(result_path,result);print('ANNIHILATION_CERTIFIED',json.dumps(result),flush=True)
    return certificate
