"""Recoverable symbolic-fusion U/V certification; --backend packed keeps the earlier evaluator.

U is always stored and exported before V. The default completes the direct
stored-A check without replay; --replay additionally verifies the export and
runs an altered-operator negative control. --through U stops after U publication.
Geometry is trusted SnapPy/Le input, not a formally proved topological identification.
"""
import argparse,copy,gzip,json,runpy
from fractions import Fraction
from pathlib import Path
import prepare_shared as P
import structural_burden as B
import structural_envelope as C
import packed_polynomial_burden as Packed
from prepare_packed import capacity
from skein_store import Store,digest
from le_geometry import peripheral,as_curve,knot,project_pd
from slide_geometry import slide
from basis_geometry import basis
from bracket_first_jet import product_jet
from quantum_longitude import K,t,x,Y,SlideReducer
from trefoil_pipeline import ROOT,encode_matrix
from annihilation_inputs import stored_operator
from annihilation_checks import implementation_manifest,preserve_sources
from parallel_backend import parallel,diagram_schedule

VERSION='enhanced-direct-certification-v1.3.0'
SCHEMA='enhanced-direct-certification-v1'


def export(path,value):
    """Publish a complete immutable export, never replace conflicting contents."""
    from os import fsync,link,unlink,open as osopen,close,O_RDONLY
    import tempfile
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    raw=json.dumps(value,sort_keys=True,separators=(',',':')).encode()
    if path.suffix=='.gz':raw=gzip.compress(raw,mtime=0)
    fd,tmp=tempfile.mkstemp(dir=path.parent,prefix='.'+path.name)
    try:
        with __import__('os').fdopen(fd,'wb') as f:f.write(raw);f.flush();fsync(f.fileno())
        try:link(tmp,path)
        except FileExistsError:
            if path.read_bytes()!=raw:raise ValueError('immutable export conflict: '+str(path))
        fd=osopen(path.parent,O_RDONLY)
        try:fsync(fd)
        finally:close(fd)
    finally:unlink(tmp)


def probe(spec,slots=250000,updates=3000000):
    """A bounded exact prefix; incomplete scores are heuristics, not proofs."""
    states={():{(0,0):(0,1,32,1)}};done=set();edges=B.U.edges_of(spec);work=0;peak=1
    for layer,v in enumerate(spec['order'],1):
        before=capacity(states);states,row=Packed.step(states,v,edges,done);done.add(v)
        work+=row['packed_updates']+row['template_updates'];peak=max(peak,before+capacity(states))
        if peak>slots or work>updates:
            return {'complete':False,'layer':layer,'updates':work,'peak':peak}
    return {'complete':True,'layer':len(spec['order']),'updates':work,'peak':peak}


def score(p):
    return (0,p['updates'],p['peak']) if p['complete'] else (1,-p['layer'],p['peak'])


def select_plan(base):
    enhanced,receipt=C.minimize(base)
    candidates=[];seen=set()
    for label,source,moves in [('compiled',base,[]),('enhanced',enhanced,receipt['moves'])]:
        for reverse in (False,True):
            order=source['order'][::(-1 if reverse else 1)]
            for offset in sorted({0,len(order)//2}):
                spec=dict(source,order=order[offset:]+order[:offset]);key=digest(spec)
                if key in seen:continue
                seen.add(key);stats=probe(spec)
                candidates.append((score(stats),spec,moves,{'seed':label,'reverse':reverse,'offset':offset,**stats}))
    _,selected,moves,stats=min(candidates,key=lambda row:row[0])
    B.replay_moves(base,moves,selected)
    return {'source_spec':base,'selected_spec':selected,'selected_moves':moves,
            'envelope_certificate':receipt,'trials':[r[3] for r in candidates],
            'selected_probe':stats,'global_minimum_claimed':False}


def require_u(store,task,folder):
    u=store.get(task,'matrix','U');path=Path(folder)/'U.json.gz'
    if u is None or not path.exists() or json.loads(gzip.decompress(path.read_bytes()))!=u:
        raise ValueError('V requires matching stored and exported U')


def as_y(poly):
    from quantum_longitude import TX
    grouped={}
    for (a,b,bp,d),c in poly.items():
        target=grouped.setdefault(d,{});m=(a,b+bp);target[m]=target.get(m,0)+c
    result={}
    for d,p in grouped.items():
        p={m:c for m,c in p.items() if c}
        if not p:continue
        a0=min(0,min(a for a,b in p));b0=min(0,min(b for a,b in p))
        result[d]=K(TX({(a-a0,b-b0):c for (a,b),c in p.items()}))*K(t)**a0*K(x)**b0
    return Y(result)


def run_packed(name,directory,through='A',replay=False):
    directory=Path(directory).resolve();directory.mkdir(parents=True,exist_ok=True)
    master=Store(directory/'family.sqlite');sources=P.source_identity()
    engine=runpy.run_path(str(ROOT/'twobridge/certify_knot.sage'))
    launch=directory/'launch.json.gz'
    if launch.exists():
        design=json.loads(gzip.decompress(launch.read_bytes()));task=design.pop('task')
        if task!=SCHEMA+'-'+digest(design):raise ValueError('launch digest mismatch')
        if design['sources']!=sources or design['checker_source']!=engine['ENTRY_SOURCE']:
            raise ValueError('sources changed: use a new run directory')
        if design['knot']!=name:raise ValueError('run directory knot mismatch')
    else:
        geo=engine['geometry'](name);p,b=geo['presentation'];rank=(p+1)//2
        import snappy
        link=snappy.Link(project_pd(knot(p,b)[0]));link.simplify('global')
        actual=link.exterior().isometry_signature(of_link=True,ignore_orientation=False,verified=True)
        expected=snappy.Link(name).exterior().isometry_signature(of_link=True,ignore_orientation=False,verified=True)
        if actual!=expected:raise ValueError('geometric orientation does not match target knot')
        points={n:peripheral(p,b,s)[0] for s,n in enumerate(('U','V'))}
        points.update(zip(('left','right'),slide(p,b)))
        design={'schema':SCHEMA,'knot':name,'rank':rank,'geometry':geo,'sources':sources,
                'implementation':implementation_manifest(),'checker_source':engine['ENTRY_SOURCE'],
                'stored_A':stored_operator(name,'A'),'no_implicit_Hhat':True,
                'verified_link_signature':actual,
                'polygons':{n:[[str(c) for c in v] for v in pts] for n,pts in points.items()}}
        task=SCHEMA+'-'+digest(design);export(launch,dict(design,task=task))
    master.put(task,'input',0,design);preserve_sources(master,task,design['implementation'])
    rank=design['rank'];print('PINNED',task,'rank',rank,'A',design['stored_A']['revision'],flush=True)
    points={n:[tuple(Fraction(c) for c in v) for v in pts] for n,pts in design['polygons'].items()}
    deps={}
    def evaluate(n,j):
        label=f'{n}:{j}';plan=master.get(task,'plan',label)
        if plan is None:
            print('PLAN_STARTED',label,flush=True)
            base,_=B.U.compile_diagram([as_curve(points[n])]+basis(j),master,r3=200,beam=50)
            plan=select_plan(base);master.put(task,'plan',label,plan)
        B.replay_moves(plan['source_spec'],plan['selected_moves'],plan['selected_spec'])
        print('PLAN_SELECTED',label,plan['selected_probe'],flush=True)
        child=Store(directory/f'{n}_{j:02d}.sqlite')
        poly,result=P.evaluate(plan['selected_spec'],child,sources=sources,checkpoint_interval=10,
                     progress=lambda e:print(json.dumps(dict(e,diagram=n,power=j)),flush=True))
        dep={'task':result['task'],'sha256':digest(result),'store':str(child.path),'plan_sha256':digest(plan)}
        master.put(task,'prepared',label,dep);master.put(task,'polynomial',label,result['polynomial']);deps[label]=dep
        value=as_y(poly)
        print('POLYNOMIAL_STORED',label,'degree',value.degree(),'updates',result['packed_updates']+result['template_updates'],flush=True)
        return value
    relations={}
    def reducer_to(maximum):
        for degree in range(rank,maximum+1):
            if degree not in relations:
                j=degree-rank;relations[degree]=evaluate('right',j)-evaluate('left',j)
        return SlideReducer(rank,relations)
    matrices={}
    for n in ('U','V'):
        if n=='V':require_u(master,task,directory)
        saved=master.get(task,'matrix',n)
        if saved is None:
            values={j:evaluate(side,j) for side,j in diagram_schedule([(n,j) for j in range(rank)])}
            raw=[values[j] for j in range(rank)]
            reducer=reducer_to(max(p.degree() for p in raw));cols=[]
            for j,value in enumerate(raw):
                reduced=reducer.reduce(value);cols.append(reduced)
                master.put(task,'column',f'{n}:{j}',[str(reduced[i]) for i in range(rank)])
            w=product_jet(points[n],0)[1](x=-2,y=-2)/6
            if w.denominator()!=1:raise ValueError('nonintegral framing')
            framing=int(w)+(n=='V');value=reducer.columns(cols)*(-K(t)**3)**(-framing)
            if P.source_identity()!=sources:raise ValueError('sources changed')
            saved={'matrix':encode_matrix(value),'framing':framing,'rank':rank,'launch':task,'dependencies':dict(deps)}
            master.put(task,'matrix',n,saved)
        deps.update(saved['dependencies']);matrices[n]=saved
        export(directory/(n+'.json.gz'),saved);print(n+'_STORED_AND_EXPORTED',flush=True)
        if through==n:return saved
    source={'U':matrices['U']['matrix'],'V':matrices['V']['matrix'],'geometry':design['geometry'],
            'framings':{n:matrices[n]['framing'] for n in matrices},'dependencies':deps}
    export(directory/'matrices.json.gz',source)
    print('DIRECT_A_IDENTITIES_STARTED',flush=True)
    E,cal=engine['forward'](source,name,geo=design['geometry'])
    check_design={'schema':'automatic-stored-A-longitude-certificate-v1','geometry':design['geometry'],
                  'matrix_sha256':digest(source),'stored_A':design['stored_A'],'calibration':cal,
                  'implementation':implementation_manifest(),'launch_task':task}
    key=digest(check_design);master.put(key,'input',0,check_design)
    checked=master.get(key,'checked_result',0)
    if checked is None:
        checked=engine['check'](E,design['stored_A'],master,key)
        checked.update(design=check_design,rank=rank,matrix_source=source,forward_action=encode_matrix(E))
        master.put(key,'checked_result',0,checked)
    # Existing independent checker consumes plain JSON.
    export(directory/'A_certificate.json',checked)
    if replay:
        engine['verify_export'](str(directory/'A_certificate.json'),master)
        changed=copy.deepcopy(checked)
        coefficients=changed['design']['stored_A']['coefficients']
        for coefficient in coefficients:
            if coefficient[:3]==[0,0,0]:
                coefficient[3]+=1
                if not coefficient[3]:coefficients.remove(coefficient)
                break
        else:coefficients.append([0,0,0,1])
        export(directory/'negative_control.json',changed)
        try:engine['verify_export'](str(directory/'negative_control.json'),Store(directory/'negative_control.sqlite'))
        except ValueError:pass
        else:raise ValueError('altered operator was accepted')
        export(directory/'replay_result.json',{'independent_replay':True,
            'altered_operator_rejected':True,'certificate_sha256':digest(checked)})
    result={'version':VERSION,'knot':name,'U_V_complete':True,'A_revision':design['stored_A']['revision'],
            'exact_residual':checked['residual'],
            'Hhat_route_started':False,'task':task}
    export(directory/'result.json',result);print('ANNIHILATION_CERTIFIED',json.dumps(result),flush=True)
    return checked


def run(name,directory,through='A',replay=False,backend='fusion',workers=2):
    if backend=='packed':return run_packed(name,directory,through,replay)
    if backend not in ('fusion','fusion-central'):raise ValueError('unknown U/V backend')
    from fusion_certification import run as fusion_run
    if backend=='fusion-central':return fusion_run(name,directory,through,replay,workers,uv_backend='central')
    return fusion_run(name,directory,through,replay,workers)


def main(argv=None):
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--knot',required=True);ap.add_argument('--directory',required=True)
    ap.add_argument('--through',choices=['U','V','A'],default='A')
    ap.add_argument('--replay',action='store_true',help='recheck the exported certificate and run the altered-operator negative control')
    ap.add_argument('--backend',choices=('fusion','fusion-central','packed'),default='fusion')
    ap.add_argument('--workers',type=int,default=2,help='maximum processes for fusion and independent algebra checks')
    a=ap.parse_args(argv)
    with parallel(a.workers,['exact-checks']):
        run(a.knot,a.directory,a.through,replay=a.replay,backend=a.backend,workers=a.workers)

if __name__=='__main__':main()
