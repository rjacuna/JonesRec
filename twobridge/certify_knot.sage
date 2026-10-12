"""Stored-A certification CLI: --route U|longitude (Sage Python).

The longitude route obtains a two-bridge presentation and peripheral words
from SnapPy, evaluates both framed slopes, then checks A(empty)=0 exactly.
Geometry is a trusted input, not a Lean-certified topological identification.
"""
import argparse, hashlib, json, sqlite3, sys, time
from pathlib import Path
from sage.all import QQ, ZZ, PolynomialRing, matrix, vector, identity_matrix
from trefoil_pipeline import ROOT, DEFAULT_DB, encode_matrix
from skein_store import Store, digest
from certification_progress import attempt, stage, report
from parallel_backend import database, parallel
from annihilation_checks import implementation_manifest, preserve_sources
from annihilation_inputs import stored_operator, convert_trace
from annihilation_trace import ForwardTrace
from quantum_longitude import K,t,x,Y,FM,tm,M,SlideReducer,oriented_longitude,semilinear_apply,eigenvalue_extension
from figure_eight_pipeline import immutable_export
from newton_trace_intertwiner import orbit_nonzero


def geometry(name):
    import snappy
    link=snappy.Link(name); exterior=link.exterior(); word=list(map(int,link.braid_word()))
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


def calibrate(raw,name):
    T=PolynomialRing(QQ,'t').fraction_field();tt=T.gen();delta=-tt**2-tt**-2
    expected=sum(T(c)*tt**(-4*e) for e,c in honest_J2(name).items())
    initial=list(map(str,[delta**i for i in range(len(raw))]));matches=[]
    for mirror in (False,True):
        S=ForwardTrace(convert_trace(raw,mirror),initial);C=S.prefix(2);q=tt**-4
        if C[0][0]+(q**2+q**-2-q-q**-1)*C[1][0]==expected:matches.append(mirror)
    if not matches:raise ValueError('no geometric handedness matches independent honest J(2)')
    return matches[0],{'honest_J2':[[e,c] for e,c in sorted(honest_J2(name).items())],
                       'matching_mirrors':matches}


def build(geo,store,manifest):
    from le_geometry import peripheral,as_curve
    from slide_geometry import slide
    from k811_longitude_first_jet import basis,product_jet
    from u_laurent_engine import compile_diagram,evaluate,to_legacy,decode
    from geometry_certificate import certify_polygon
    p,b=geo['presentation'];rank=(p+1)//2
    design={'schema':'automatic-full-longitude-v1','geometry':geo,'implementation':manifest,
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    task=digest(design);store.put(task,'input',0,design)
    store.put(task,'source',0,Path(__file__).read_text());preserve_sources(store,task,manifest)
    old=store.get(task,'matrix',0)
    if old is not None:return old
    curves={'U':peripheral(p,b,0)[0],'V':peripheral(p,b,1)[0]}
    curves.update(dict(zip(('left','right'),slide(p,b))))
    dependencies={}
    def value(name,j):
        report('longitude_column_started',slope=name,core_power=j)
        spec,compilation=compile_diagram([as_curve(curves[name])]+basis(j),store,r3=200,beam=50)
        source=digest({'schema':'automatic-longitude-Laurent-v1','compilation':compilation})
        store.put(source,'input',0,{'compilation':compilation})
        result=store.get(source,'result',0);reused=result is not None
        if reused:output=decode(result['polynomial'])
        else:
            output,stats=evaluate(spec,store,source,max_states=None,progress=True)
            result=store.get(source,'result',0)
        dependencies[f'{name}:{j}']={'task':source,'sha256':digest(result)}
        report('longitude_column_completed',slope=name,core_power=j,reused=reused)
        formal=to_legacy(output)
        return Y(sum(K(c.numerator()(t))/K(c.denominator()(t))*x**(a+bb)*Y.gen()**d
                     for (a,bb,d),c in formal.dict().items()))
    for name,points in curves.items():store.put(task,'polygon',name,certify_polygon(points))
    columns={name:[value(name,j) for j in range(rank)] for name in ('U','V')}
    maximum=max(c.degree() for cols in columns.values() for c in cols)
    rows={rank+j:value('right',j)-value('left',j) for j in range(maximum-rank+1)}
    reducer=SlideReducer(rank,rows);raw=[];framings={}
    for slope,name in enumerate(('U','V')):
        w=product_jet(curves[name],0)[1](x=-2,y=-2)/6
        if w not in ZZ:raise ValueError('nonintegral framing')
        framings[name]=int(w+slope)
        raw.append(reducer.columns(columns[name])*(-K(t)**3)**(-int(w+slope)))
    result={'U':encode_matrix(raw[0]),'V':encode_matrix(raw[1]),'geometry':geo,
            'slide_rows':{str(d):str(v) for d,v in rows.items()},'framings':framings,
            'dependencies':dependencies,'design_sha256':task}
    store.put(task,'matrix',0,result);return result


def forward(source,name):
    raw=[matrix(K,source[k]) for k in ('U','V')]
    mirror,calibration=calibrate(source['U'],name)
    D=oriented_longitude(*raw,trace_sign=-1,boundary_sign=-1)
    inverse=raw[0].apply_map(lambda c:eigenvalue_extension(c,-1))-D
    rank=D.nrows()
    for A,B,sign in ((D,inverse,-1),(inverse,D,1)):
        product=matrix(FM,rank,rank,lambda i,j:semilinear_apply(A,B.column(j),sign)[i])
        if product!=identity_matrix(FM,rank):raise ValueError('quantum longitude inverse identity failed')
    if mirror:
        from twist52_pipeline import mirror_coefficient
        D=D.apply_map(mirror_coefficient)
    ratio=-(tm**-2*M-tm**2/M)/(M-1/M)
    return D/ratio,dict(calibration,mirror=mirror)


def check(E,A,store,task):
    rank=E.nrows()
    coefficients=[sum((FM(c)*tm**(-4*(e-j))*M**(2*j)
                       for b,j,e,c in A['coefficients'] if b==i),FM(0)) for i in range(A['order']+1)]
    if not coefficients[-1]:raise ValueError('zero stored leading coefficient')
    state=vector(FM,[1]+[0]*(rank-1));residual=vector(FM,rank)
    for i,c in enumerate(coefficients):
        store.put(task,'empty_orbit',i,list(map(str,state)));residual+=c*state
        if i+1<len(coefficients):state=semilinear_apply(E,state,-1)
    if residual:raise ValueError('stored A does not annihilate empty')
    T=PolynomialRing(QQ,'t').fraction_field();tt=T.gen();P=PolynomialRing(T,'s');F=P.fraction_field();s=F.gen()
    def convert(c):
        def coeff(a):
            def sub(p):return sum(F(v)*(tt**-2*s)**j for j,v in enumerate(p.list()))
            return sub(a.numerator())/sub(a.denominator())
        def sub(p):return sum(coeff(a)*tt**i for i,a in enumerate(p.list()))
        return F(sub(c.numerator())/sub(c.denominator()))
    guards={}
    for c in E.list()+coefficients:
        if str(c) not in guards:guards[str(c)]=orbit_nonzero(convert(c).denominator(),-2)
    return {'stored_A_in_Ann_J':True,'residual':list(map(str,residual)),
            'regularity':guards,'operator_coefficients':list(map(str,coefficients)),
            'minimality_claimed':False,'lean_certified':False,'no_left_factor_cancelled':True,
            'geometric_kernel_evaluation_is_input_assumption':True}


def longitude(name,store,rebuild=False,operator_db=None,operator_revision=None):
    manifest=implementation_manifest();geo=geometry(name)
    source=None
    if not rebuild:
        files={'3_1':'trefoil_quantum_longitude_4d9d84c224bd3b6e.json',
               '4_1':'figure_eight_quantum_longitude_9b113af04bc78243.json',
               '5_2':'twist52_quantum_longitude_071db4f22c9015cb.json'}
        if name in files:source=json.loads((ROOT/'aj/data'/files[name]).read_text())
    with stage('longitude_matrix_inputs',knot=name):
        if source is None:source=build(geo,store,manifest)
        E,calibration=forward(source,name)
    A=stored_operator(name,'A',path=operator_db,revision=operator_revision)
    design={'schema':'automatic-stored-A-longitude-certificate-v1','geometry':geo,
            'matrix_sha256':digest(source),'stored_A':A,'calibration':calibration,
            'implementation':manifest,'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    task=digest(design);store.put(task,'input',0,design);store.put(task,'matrix_source',0,source)
    store.put(task,'source',0,Path(__file__).read_text());preserve_sources(store,task,manifest)
    result=store.get(task,'checked_result',0)
    if result is None:
        with stage('stored_A_longitude_exact_certificate',knot=name):result=check(E,A,store,task)
        if implementation_manifest()!=manifest:raise ValueError('source changed during computation')
        result.update(design=design,rank=E.nrows(),matrix_source=source,
                      forward_action=encode_matrix(E))
        store.put(task,'checked_result',0,result)
    path=immutable_export('stored_A_longitude_'+name,result)
    print('CERTIFIED',name,path,flush=True);return result


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--knot',nargs='+',required=True);ap.add_argument('--route',choices=('U','longitude'),default='longitude')
    ap.add_argument('--db',default=str(DEFAULT_DB));ap.add_argument('--workers',type=int,default=1)
    ap.add_argument('--verbose',action='store_true');ap.add_argument('--rebuild-longitude',action='store_true')
    ap.add_argument('--operator-db');ap.add_argument('--operator-revision',type=int)
    args=ap.parse_args()
    with database(args.db),parallel(args.workers):
        store=Store(DEFAULT_DB)
        for name in args.knot:
            with attempt(store,args.verbose,knot=name,route=args.route):
                if args.route=='longitude':longitude(name,store,args.rebuild_longitude,args.operator_db,args.operator_revision)
                else:
                    if args.operator_db or args.operator_revision:raise ValueError('operator selection currently applies to the longitude route')
                    from automate_stored_annihilation import run
                    from annihilation_inputs import SMALL
                    if name in SMALL:run(name,verbose=args.verbose)
                    else:
                        geo=geometry(name);run(name,presentation=geo['presentation'],braid=geo['braid'],verbose=args.verbose)
