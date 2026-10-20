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

VERSION='symbolic-fusion-certification-v1.1.0'
CATALOG=ROOT/'twobridge/data/symbolic_fusion'
RUNTIME=ROOT/'twobridge/symbolic_fusion_runtime'


def prepare(name,geometry,path):
    """Use the saved validated presentation, or compile the peripheral geometry."""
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
        from le_geometry import peripheral,as_curve
        from slide_geometry import slide
        from punctured_fusion import compile_morse
        from u_support import writhe
        p,b=geometry['presentation'];rank=(p+1)//2
        curves={side:peripheral(p,b,slope)[0] for slope,side in enumerate(('U','V'))}
        curves.update(zip(('left','right'),slide(p,b)))
        designs={}
        for side,curve in curves.items():
            diagram=compile_morse([curve],horizontal_shear=Fraction(10),loop_slice=Fraction(1,2))
            w=writhe(as_curve(curve))
            designs[side]={'diagram':diagram,'framing':w-diagram['writhes'][0],'surface_writhe':w,
                           'maximum_power':rank-1 if side in ('U','V') else 2*rank-3}
        design={'rank':rank,'designs':designs}
        origin={'kind':'compiled-peripheral','geometry':geometry}
    export(path/'design.json',design)
    export(path/'presentation.json',{'knot':name,'geometry':geometry,'origin':origin})
    return design


def construct(name,directory,geometry,workers=2,through='V',uv_backend='resident'):
    directory=Path(directory).resolve();directory.mkdir(parents=True,exist_ok=True)
    if workers<1:raise ValueError('workers must be positive')
    if uv_backend not in ('resident','central'):raise ValueError('unknown fusion evaluator')
    design=prepare(name,geometry,directory)
    command=['sage','-python',str(RUNTIME/'optimized.py'),'--design',str(directory/'design.json'),
             '--out',str(directory),'--workers',str(workers),'--half-first','--through',through,'--backend',uv_backend]
    print('SYMBOLIC_FUSION_STARTED',name,directory,flush=True)
    with (directory/'run.log').open('ab') as log:
        subprocess.run(command,check=True,stdout=log,stderr=subprocess.STDOUT,
                       env={**os.environ,'OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1'})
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
