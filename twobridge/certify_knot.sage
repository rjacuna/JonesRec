"""Stored-A certification CLI: --route U|longitude (Sage Python).

The longitude route obtains a two-bridge presentation and peripheral words
from SnapPy, evaluates both framed slopes, then checks A(empty)=0 exactly.
Geometry is a trusted input, not a Lean-certified topological identification.
"""
import argparse, contextlib, hashlib, json, sqlite3, sys, time
from pathlib import Path
from sage.all import QQ, ZZ, PolynomialRing, matrix, vector
from trefoil_pipeline import ROOT, DEFAULT_DB, encode_matrix
from skein_store import Store, digest
from certification_progress import attempt, stage, report
from parallel_backend import database, parallel, ordered_map, width, ProcessMap, diagram_schedule
from computation_resources import add_resource_arguments, resources_from_args, resources
from annihilation_checks import implementation_manifest, preserve_sources
from annihilation_inputs import stored_operator, convert_trace, validate_operator
from annihilation_trace import ForwardTrace
from quantum_longitude import K,t,x,Y,FM,tm,M,SlideReducer,oriented_longitude,semilinear_apply,eigenvalue_extension,laurent_sum,inverse_identity_column
from figure_eight_pipeline import immutable_export
from newton_trace_intertwiner import orbit_nonzero

ENTRY_PATH=Path(__file__).resolve()
ENTRY_SOURCE=ENTRY_PATH.read_text()
ENTRY_HASH=hashlib.sha256(ENTRY_SOURCE.encode()).hexdigest()
VERSION='longitude-certification-v2.3.0'


def source_barrier(manifest):
    if hashlib.sha256(ENTRY_PATH.read_bytes()).hexdigest()!=ENTRY_HASH or implementation_manifest()!=manifest:
        raise ValueError('source changed during computation')


def geometry(name, link=None):
    import snappy
    if link is None: link=snappy.Link(name)
    exterior=link.exterior(); word=list(map(int,link.braid_word()))
    pair=exterior.is_two_bridge()
    if pair:
        b,p=map(int,pair); b%=p
        if b%2==0:b=p-b
        method='SnapPy is_two_bridge'
    elif word and set(map(abs,word))=={1} and len(set(word))==1 and len(word)%2:
        p,b=len(word),1;method='SnapPy two-strand torus braid'
    else:
        raise ValueError('automatic geometry currently requires a two-bridge knot or a two-strand torus braid')
    group=exterior.fundamental_group()
    return {'knot':name,'presentation':[p,b],'snappy_version':snappy.__version__,
            'method':method,'braid':word,'PD':link.PD_code(),
            'generators':group.generators(),'relators':group.relators(),
            'peripheral_curves':group.peripheral_curves(),
            'geometry_scope':'trusted SnapPy identification and Le rectangular peripheral construction'}


def honest_J2(name):
    # Read the actual value used by the stored operator computation, never
    # choose a mirror by trying to make the stored recurrence vanish.
    with sqlite3.connect((ROOT/'out/jonesrec.sqlite').as_uri()+'?mode=ro',uri=True) as db:
        row=db.execute('SELECT value FROM honest WHERE knot=? AND n=2',(name,)).fetchone()
    if row is None:raise ValueError('independent honest J(2) is required to fix stored handedness')
    sys.path.insert(0,str(ROOT/'skein'))
    from import_cache import parse
    return parse(row[0])


def calibrate(raw,name,honest=None,geo=None,handedness=None):
    T=PolynomialRing(QQ,'t').fraction_field();tt=T.gen();delta=-tt**2-tt**-2
    honest=honest_J2(name) if honest is None else honest
    expected=sum(T(c)*tt**(-4*e) for e,c in honest.items())
    initial=list(map(str,[delta**i for i in range(len(raw))]));matches=[]
    for mirror in (False,True):
        S=ForwardTrace(convert_trace(raw,mirror),initial);C=S.prefix(2);q=tt**-4
        if C[0][0]+(q**2+q**-2-q-q**-1)*C[1][0]==expected:matches.append(mirror)
    if not matches:raise ValueError('no geometric handedness matches independent honest J(2)')
    justification='unique independent J(2) match'
    selected=matches[0]
    if handedness is not None:
        selected=handedness=='mirror'
        if selected not in matches:raise ValueError('explicit handedness conflicts with honest J(2)')
        justification='explicit trusted geometric handedness'
    elif len(matches)>1:
        geo=geometry(name) if geo is None else geo;p,b=geo['presentation']
        # Schubert classification, Rasmussen math/0204056, Prop2.1 remark2.
        if (b*b+1)%p:raise ValueError('ambiguous J(2); supply independently established --handedness')
        justification='Schubert amphichirality criterion b^2=-1 mod p'
    return selected,{'honest_J2':[[e,c] for e,c in sorted(honest.items())],
                       'matching_mirrors':matches,'justification':justification}


def publish_u_matrix(store,task,geo,value,framing,dependencies):
    record={'matrix':value,'framing':framing,'dependencies':dependencies,
            'geometry':geo,'rank':len(value),'design_sha256':task}
    store.put(task,'slope_matrix','U',record)
    path=immutable_export('U_longitude_'+geo['knot'],record)
    publication={'matrix_sha256':digest(record),'path':str(path)}
    store.put(task,'U_publication',0,publication)
    report('U_stored_and_exported',task=task,path=str(path),rank=len(value))
    print('U_STORED_AND_EXPORTED',path,flush=True)


def build(geo,store,manifest,backend='merged',checkpoint_every=5,reuse_workers=False):
    from le_geometry import peripheral,as_curve
    from slide_geometry import slide
    from basis_geometry import basis
    from bracket_first_jet import product_jet
    from u_laurent_engine import compile_diagram,to_legacy,decode
    if backend=='v2':
        from u_laurent_engine import evaluate,VERSION as ENGINE
    else:
        from longitude_laurent_engine import evaluate,VERSION as ENGINE
    from geometry_certificate import certify_polygon
    p,b=geo['presentation'];rank=(p+1)//2
    design={'schema':'automatic-full-longitude-v3-U-first','geometry':geo,'implementation':manifest,
            'source_sha256':ENTRY_HASH,'backend':backend,'engine':ENGINE}
    task=digest(design);store.put(task,'input',0,design)
    store.put(task,'source',0,ENTRY_SOURCE);preserve_sources(store,task,manifest)
    old=store.get(task,'matrix',0)
    def publish_u(value,framing,dependencies):
        publish_u_matrix(store,task,geo,value,framing,dependencies)
    if old is not None:
        prior_u=store.get(task,'slope_matrix','U')
        publish_u(old['U'],old['framings']['U'],prior_u['dependencies'] if prior_u else old['dependencies'])
        return old
    curves={'U':peripheral(p,b,0)[0],'V':peripheral(p,b,1)[0]}
    curves.update(dict(zip(('left','right'),slide(p,b))))
    dependencies={}
    def value(work):
        name,j=work
        report('longitude_column_started',slope=name,core_power=j)
        spec,compilation=compile_diagram([as_curve(curves[name])]+basis(j),store,r3=200,beam=50)
        source=digest({'schema':'automatic-longitude-Laurent-v2','compilation':compilation,'engine':ENGINE,'backend':backend})
        store.put(source,'input',0,{'compilation':compilation})
        result=store.get(source,'result',0);reused=result is not None
        if reused:output=decode(result['polynomial'])
        else:
            options={} if backend=='v2' else {'merge_meridians':backend=='merged'}
            output,stats=evaluate(spec,store,source,max_states=None,progress=True,
                                  checkpoint_every=checkpoint_every,**options)
            result=store.get(source,'result',0)
        report('longitude_column_completed',slope=name,core_power=j,reused=reused)
        out=Y(sum(K(c)*K(t)**e*K(x)**(a+bb)*Y.gen()**d for (e,a,bb,d),c in output.items()))
        return name,j,str(out),{'task':source,'sha256':digest(result)}
    worker_pool=None
    def collect(stage_name,work):
        result={}
        for name,j,out,dep in ordered_map(stage_name,value,diagram_schedule(work),key={'task':task,'phase':stage_name},pool=worker_pool):
            result[name,j]=Y(out);dependencies[f'{name}:{j}']=dep
        return result
    # One fixed dispatcher captures all four immutable curves. Workers read
    # newly committed parent facts per job; only the parent advances phases.
    with contextlib.ExitStack() as stack:
        if reuse_workers and width('columns')==width('slides') and width('columns')>1:
            worker_pool=stack.enter_context(ProcessMap('columns',value))
        for name,points in curves.items():store.put(task,'polygon',name,certify_polygon(points))
        # Complete and publish U before launching any V evaluation. Neither phase
        # starts the Hhat route; direct longitude certification consumes both.
        raw=[];framings={};rows={};slide_values={}
        for name in ('U','V'):
            if name=='V' and store.get(task,'U_publication',0) is None:
                raise ValueError('V requires a durably published U matrix')
            saved=store.get(task,'completed_slope',name)
            if saved is None:
                values=collect('columns',[(name,j) for j in range(rank)])
                columns=[values[name,j] for j in range(rank)]
                maximum=max(c.degree() for c in columns)
                missing=[(side,j) for side in ('left','right') for j in range(maximum-rank+1)
                         if (side,j) not in slide_values]
                slide_values.update(collect('slides',missing))
                rows.update({rank+j:slide_values['right',j]-slide_values['left',j]
                             for j in range(maximum-rank+1)})
                reducer=SlideReducer(rank,rows)
                w=product_jet(curves[name],0)[1](x=-2,y=-2)/6
                if w not in ZZ:raise ValueError('nonintegral framing')
                framing=int(w+(name=='V'))
                encoded=encode_matrix(reducer.columns(columns)*(-K(t)**3)**(-framing))
                saved={'matrix':encoded,'framing':framing,'dependencies':dict(dependencies),
                       'slide_rows':{str(d):str(v) for d,v in rows.items()}}
                source_barrier(manifest);store.put(task,'completed_slope',name,saved)
            dependencies.update(saved['dependencies'])
            rows.update({int(d):Y(v) for d,v in saved['slide_rows'].items()})
            framings[name]=saved['framing'];raw.append(saved['matrix'])
            if name=='U':publish_u(saved['matrix'],saved['framing'],saved['dependencies'])
        result={'U':raw[0],'V':raw[1],'geometry':geo,
                'slide_rows':{str(d):str(v) for d,v in rows.items()},'framings':framings,
                'dependencies':dependencies,'design_sha256':task}
        source_barrier(manifest);store.put(task,'matrix',0,result);return result


def forward(source,name,honest=None,geo=None,handedness=None):
    raw=[matrix(K,source[k]) for k in ('U','V')]
    mirror,calibration=calibrate(source['U'],name,honest,geo,handedness)
    D=oriented_longitude(*raw,trace_sign=-1,boundary_sign=-1)
    inverse=raw[0].apply_map(lambda c:eigenvalue_extension(c,-1))-D
    rank=D.nrows()
    pairs=((D,inverse,-1),(inverse,D,1))
    def check_column(item):
        side,j=item
        A,B,sign=pairs[side]
        return inverse_identity_column(A,B,j,sign)
    jobs=[(side,j) for side in range(2) for j in range(rank)]
    # Tiny rank-two checks cost less than starting a process pool.
    checks=map(check_column,jobs) if rank<=2 else ordered_map('exact-checks',check_column,jobs)
    if not all(checks):
        raise ValueError('quantum longitude inverse identity failed')
    if mirror:
        from twist52_pipeline import mirror_coefficient
        D=D.apply_map(mirror_coefficient)
    ratio=-(tm**-2*M-tm**2/M)/(M-1/M)
    return D/ratio,dict(calibration,mirror=mirror)


def check(E,A,store,task):
    validate_operator(A)
    rank=E.nrows()
    terms=[{} for _ in range(A['order']+1)]
    for b,j,e,c in A['coefficients']:
        power=(-4*(e-j),2*j)
        terms[b][power]=terms[b].get(power,0)+c
    coefficients=list(map(laurent_sum,terms))
    if not coefficients[-1]:raise ValueError('zero stored leading coefficient')
    state=vector(FM,[1]+[0]*(rank-1));residual=vector(FM,rank)
    for i,c in enumerate(coefficients):
        store.put(task,'empty_orbit',i,list(map(str,state)));residual+=c*state
        if i+1<len(coefficients):state=semilinear_apply(E,state,-1)
    if residual:raise ValueError('stored A does not annihilate empty')
    T=PolynomialRing(QQ,'t').fraction_field();tt=T.gen();P=PolynomialRing(T,'s');F=P.fraction_field();s=F.gen()
    def convert(c):
        # Clear coefficient denominators once, then substitute M=t^-2*s
        # by reindexing monomials. Normalize only the resulting fraction.
        from sage.all import lcm
        parts=(c.numerator(),c.denominator())
        common=lcm([a.denominator() for part in parts for a in part.list()])
        def sub(part):
            rows={}
            for i,a in enumerate(part.list()):
                if not a:continue
                for j,v in (a*common).numerator().dict().items():
                    row=rows.setdefault(j,{})
                    exponent=i-2*j
                    row[exponent]=row.get(exponent,0)+v
            coefficients={}
            for j,row in rows.items():
                low=min(row)
                coefficients[j]=T(T.ring()({e-low:v for e,v in row.items()}))*tt**low
            return P(coefficients)
        return F(sub(parts[0]))/F(sub(parts[1]))
    unique={str(c):c for c in E.list()+coefficients}
    def regularity(item):
        name,c=item
        return name,orbit_nonzero(convert(c).denominator(),-2)
    items=list(unique.items())
    guards=dict(map(regularity,items) if rank<=2 else ordered_map('exact-checks',regularity,items))
    return {'stored_A_in_Ann_J':True,'residual':list(map(str,residual)),
            'regularity':guards,'operator_coefficients':list(map(str,coefficients)),
            'minimality_claimed':False,'lean_certified':False,'no_left_factor_cancelled':True,
            'geometric_kernel_evaluation_is_input_assumption':True}


def longitude(name,store,rebuild=False,operator_db=None,operator_revision=None,
              backend='fusion',checkpoint_every=5,handedness=None,reuse_workers=False,fusion_directory=None):
    # Fail early and pin exact records before any geometric contraction.
    manifest=implementation_manifest();A=stored_operator(name,'A',path=operator_db,revision=operator_revision)
    honest=honest_J2(name)
    launch={'schema':VERSION+'-launch','knot':name,'stored_A':A,
            'honest_J2':[[e,c] for e,c in sorted(honest.items())],
            'implementation':manifest,'source_sha256':ENTRY_HASH,'backend':backend,
            'handedness':handedness}
    launch_task=digest(launch);store.put(launch_task,'input',0,launch)
    store.put(launch_task,'source',0,ENTRY_SOURCE);preserve_sources(store,launch_task,manifest)
    report('longitude_inputs_pinned',task=launch_task,operator_revision=A['revision'],backend=backend,
           column_workers=width('columns'),slide_workers=width('slides'),frontier_workers=width('frontier'),
           checkpoint_every=checkpoint_every)
    location=Path(fusion_directory) if fusion_directory else ROOT/'out'/'fusion-longitude'/name
    prior=location/'presentation.json'
    geo=json.loads(prior.read_text())['geometry'] if backend in ('fusion','fusion-central') and prior.exists() else geometry(name)
    if geo['knot']!=name:raise ValueError('run directory knot mismatch')
    source=None
    if not rebuild:
        files={'3_1':'trefoil_quantum_longitude_4d9d84c224bd3b6e.json',
               '4_1':'figure_eight_quantum_longitude_9b113af04bc78243.json',
               '5_2':'twist52_quantum_longitude_071db4f22c9015cb.json'}
        if name in files:source=json.loads((ROOT/'aj/data'/files[name]).read_text())
    with stage('longitude_matrix_inputs',knot=name):
        if backend in ('fusion','fusion-central'):
            from fusion_certification import construct
            location=Path(fusion_directory) if fusion_directory else ROOT/'out'/'fusion-longitude'/name
            source=construct(name,location,geo,workers=max(1,width('exact-checks')),uv_backend='central' if backend=='fusion-central' else 'resident')
        elif source is None:source=build(geo,store,manifest,backend,checkpoint_every,reuse_workers=reuse_workers)
        else:publish_u_matrix(store,launch_task,geo,source['U'],source.get('framings',source.get('surface_framing_exponents',{})).get('U'),source.get('dependencies',{}))
        E,calibration=forward(source,name,honest,geo,handedness)
    design={'schema':'automatic-stored-A-longitude-certificate-v1','geometry':geo,
            'matrix_sha256':digest(source),'stored_A':A,'calibration':calibration,
            'implementation':manifest,'source_sha256':ENTRY_HASH,'launch_task':launch_task}
    task=digest(design);store.put(task,'input',0,design);store.put(task,'matrix_source',0,source)
    store.put(task,'source',0,ENTRY_SOURCE);preserve_sources(store,task,manifest)
    result=store.get(task,'checked_result',0)
    if result is None:
        with stage('stored_A_longitude_exact_certificate',knot=name):result=check(E,A,store,task)
        source_barrier(manifest)
        result.update(design=design,rank=E.nrows(),matrix_source=source,
                      forward_action=encode_matrix(E))
        store.put(task,'checked_result',0,result)
    path=immutable_export('stored_A_longitude_'+name,result)
    print('CERTIFIED',name,path,flush=True);return result


def verify_export(path,store):
    """Re-execute checks; never trust the producer's successful flags/cache."""
    receipt=json.loads(Path(path).read_text());design=receipt['design'];source=receipt['matrix_source']
    if digest(source)!=design['matrix_sha256']:raise ValueError('exported matrix digest mismatch')
    validate_operator(design['stored_A'])
    pinned=dict(design['calibration']['honest_J2'])
    E,calibration=forward(source,design['geometry']['knot'],pinned,design['geometry'],
                          None if 'explicit' not in design['calibration'].get('justification','') else
                          ('mirror' if design['calibration']['mirror'] else 'plain'))
    if encode_matrix(E)!=receipt['forward_action']:raise ValueError('exported forward action mismatch')
    task=digest({'schema':'longitude-independent-replay-v1','receipt':digest(receipt),'verifier':ENTRY_HASH})
    checked=check(E,design['stored_A'],store,task)
    if checked['operator_coefficients']!=receipt['operator_coefficients']:raise ValueError('exported coefficient mismatch')
    store.put(task,'checked_replay',0,{'receipt_sha256':digest(receipt),'all_checks_reexecuted':True})
    print('VERIFIED EXPORT',path,flush=True);return checked


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    add_resource_arguments(ap)
    ap.add_argument('--knot',nargs='+');ap.add_argument('--route',choices=('U','longitude'),default='longitude')
    ap.add_argument('--db',default=str(DEFAULT_DB));ap.add_argument('--workers',type=int,default=2)
    ap.add_argument('--verbose',action='store_true');ap.add_argument('--rebuild-longitude',action='store_true')
    ap.add_argument('--operator-db');ap.add_argument('--operator-revision',type=int)
    ap.add_argument('--backend',choices=('fusion','fusion-central','merged','unmerged','v2'),default='fusion')
    ap.add_argument('--directory',help='symbolic fusion run directory (one knot per directory)')
    ap.add_argument('--checkpoint-every',type=int,default=5)
    ap.add_argument('--reuse-diagram-workers',action='store_true',help='retain one worker pool across longitude columns and slides')
    ap.add_argument('--parallel-stages',nargs='+',default=['columns','slides','exact-checks'])
    ap.add_argument('--handedness',choices=('plain','mirror'))
    ap.add_argument('--verify-certificate')
    args=ap.parse_args()
    if args.checkpoint_every<1:ap.error('--checkpoint-every must be positive')
    if not args.knot and not args.verify_certificate:ap.error('provide --knot or --verify-certificate')
    if args.directory and len(args.knot or [])!=1:ap.error('--directory requires exactly one knot')
    with resources(resources_from_args(args)),database(args.db),parallel(args.workers,args.parallel_stages):
        store=Store(DEFAULT_DB)
        if args.verify_certificate:verify_export(args.verify_certificate,store)
        for name in args.knot or []:
            with attempt(store,args.verbose,knot=name,route=args.route):
                if args.route=='longitude':longitude(name,store,args.rebuild_longitude,args.operator_db,args.operator_revision,
                                                     args.backend,args.checkpoint_every,args.handedness,args.reuse_diagram_workers,args.directory)
                else:
                    if args.operator_db or args.operator_revision:raise ValueError('operator selection currently applies to the longitude route')
                    from automate_stored_annihilation import run
                    from annihilation_inputs import SMALL
                    if name in SMALL:run(name,verbose=args.verbose)
                    else:
                        geo=geometry(name);run(name,presentation=geo['presentation'],braid=geo['braid'],verbose=args.verbose)
