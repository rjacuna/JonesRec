"""Evaluated FireFly/FiniteFlow orbit kernels with the existing exact checker.

Load with runpy.run_path from sage -python. New source suffixes deliberately
leave the broad .py manifests of existing long-running producers unchanged.
No timeout or finite state guard is imposed. Native results are candidates.
"""
import base64,hashlib,json,subprocess,time,zlib
from pathlib import Path
from sage.all import QQ,GF,PolynomialRing,matrix,vector,lcm,gcd
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from annihilation_trace import ForwardTrace
from annihilation_inputs import load,stored_operator
from annihilation_orbit_crt import prepare
from certify_stored_annihilation import run as certify,source_hashes
from figure_eight_pipeline import immutable_export
from certification_progress import report,stage

HERE=ROOT/'twobridge/native_reconstruction'
NATIVE=ROOT/'out/native-reconstruction'

def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def versions(backend):
    dependency=NATIVE/'deps'/('firefly-maintained' if backend=='firefly' else 'finiteflow')
    revision=subprocess.check_output(['git','-C',str(dependency),'rev-parse','HEAD'],text=True).strip()
    if subprocess.check_output(['git','-C',str(dependency),'status','--porcelain'],text=True).strip():
        raise ValueError('upstream checkout modified; bind a clean pinned revision')
    files=[HERE/'backend.sage',HERE/('firefly_kernel.cpp' if backend=='firefly' else 'finiteflow_kernel.wl')]
    lib=NATIVE/'install/lib'/('libfirefly.dylib' if backend=='firefly' else 'libfflow.dylib')
    files.append(lib)
    files.append(NATIVE/'install/firefly_kernel' if backend=='firefly' else NATIVE/'install/mathlink/fflowmlink.dylib')
    dependencies={}
    for p in files:
        if p.suffix=='.dylib' or p.name=='firefly_kernel':
            linked=subprocess.check_output(['otool','-L',str(p)],text=True)
            for line in linked.splitlines()[1:]:
                path=Path(line.strip().split(' (')[0])
                if str(path).startswith('/opt/homebrew/') and path.is_file():dependencies[str(path)]=sha(path)
    return {'backend':backend,'upstream_revision':revision,'files':{str(p.relative_to(ROOT)):sha(p) for p in files},
            'linked_homebrew_libraries':dependencies,
            'single_worker':True,'variables_evaluated':['u','s'],'upstream_unmodified':True}

def run_kernel(rows,backend,directory):
    """rows are orbit vectors; numerical equations are their transpose."""
    directory=Path(directory);directory.mkdir(parents=True,exist_ok=True)
    output=directory/'candidate.txt'
    if output.exists():raise ValueError('candidate path already exists; reuse its immutable binding or choose a fresh attempt')
    order=len(rows)-1;equations=len(rows[0]);C=PolynomialRing(QQ,names=('u','s'))
    polynomials=[[C(rows[j][i]) for j in range(order)]+[-C(rows[-1][i])] for i in range(equations)]
    text=lambda c:str(c).replace('**','^')
    if backend=='firefly':
        source=directory/'matrix.sparse'
        with source.open('x') as out:
            out.write(str(equations*(order+1))+'\n')
            for row in polynomials:
                for c in row:
                    out.write(str(len(c.dict()))+'\n')
                    for (i,j),a in sorted(c.dict().items()):out.write('%s %s %s\n'%(i,j,a))
        command=[str(NATIVE/'install/firefly_kernel'),str(source),str(equations),str(order),str(output),str(directory/'probes.txt')]
    elif backend=='finiteflow':
        source=directory/'matrix.wl';source.write_text('{{u,s},{'+','.join('{'+','.join(text(c) for c in row)+'}' for row in polynomials)+'}}\n')
        command=['wolframscript','-file',str(HERE/'finiteflow_kernel.wl'),str(source),str(output),str(NATIVE/'deps'),str(NATIVE/'install'),str(directory)]
    else:raise ValueError('unknown native reconstruction backend')
    start=time.perf_counter()
    with (directory/'native.log').open('xb') as log:
        done=subprocess.run(command,cwd=directory,stdin=subprocess.DEVNULL,stdout=log,stderr=subprocess.STDOUT)
    elapsed=time.perf_counter()-start
    if done.returncode:raise ArithmeticError('native reconstruction failed; retained log: '+str(directory/'native.log'))
    K=C.fraction_field();lines=output.read_text().splitlines()
    if len(lines)!=order+1:raise ValueError('wrong number of reconstructed coefficients')
    w=list(map(K,lines))
    if w[-1]!=1:raise ValueError('last coefficient normalization differs')
    return w,{'wall_seconds':elapsed,'input_sha256':sha(source),'candidate_sha256':sha(output),
              'files':{p.name:sha(p) for p in directory.iterdir() if p.is_file()},
              'log':(directory/'native.log').read_text(),'candidate_verified':False}

def witness(parent,order,backend,store):
    task,data=prepare(parent,order,store)
    identity=versions(backend)
    native_task=digest({'schema':'native-evaluated-orbit-v1','input':task,'prepared_sha256':digest(data),'backend':identity})
    old=store.get(native_task,'candidate_witness',0)
    if old is not None:return old
    attempt=len(store.slots(native_task,'native_attempt'))
    directory=NATIVE/'runs'/native_task/str(attempt)
    store.put(native_task,'input',0,{'prepared':data,'backend':identity})
    store.put(native_task,'native_attempt',attempt,{'directory':str(directory.relative_to(ROOT))})
    for name in ('backend.sage','firefly_kernel.cpp','finiteflow_kernel.wl'):
        store.put(native_task,'source',name,(HERE/name).read_text())
    try:
        with stage('native_'+backend+'_evaluation_reconstruction'):
            w,observations=run_kernel(data['rows'],backend,directory)
    except Exception as error:
        store.put(native_task,'native_attempt_failed',attempt,{'error':str(error)})
        raise
    store.event(native_task,'native_measurement',**observations)
    for p in directory.iterdir():
        if p.is_file():store.put(native_task,'native_artifact',str(attempt)+'/'+p.name,
            {'sha256':sha(p),'encoding':'zlib-base64','payload':base64.b64encode(zlib.compress(p.read_bytes(),6)).decode()})
    # Restore the exact t-gauge, removed monomial/content, and orbit scale.
    C=PolynomialRing(QQ,names=('u','s'));F=C.fraction_field()
    B=PolynomialRing(QQ,names=('t','s'));K=B.fraction_field();t,s=map(K,B.gens())
    def lift(c):
        c=F(c)
        def sub(p):return sum(K(a)*t**(data['descent_power']*i)*s**j for (i,j),a in p.dict().items())
        return sub(c.numerator())/sub(c.denominator())
    R=[lift(c)*t**(-f['t_power'])/lift(f['content'])/K(f['orbit_scale']) for c,f in zip(w,data['factors'])]
    common=lcm([c.denominator() for c in R]);poly=[B(common*c) for c in R];content=gcd(poly)
    R=[K(c//content) for c in poly]
    saved=[store.get(data['parent'],'orbit',j) for j in range(order+1)]
    if [digest(c) for c in saved]!=data['saved_orbit_sha256']:raise ValueError('orbit input binding changed')
    if identity!=versions(backend):raise ValueError('native implementation changed during reconstruction')
    result={'schema':'native-evaluated-orbit-candidate-v1','parent':parent,'native_task':native_task,
            'stored_H':data['stored_H'],'left_multiplier':list(map(str,R)),'left_multiplier_order':order,
            'orbit_witness':saved,'backend':identity,'native_observations':observations,
            'exact_original_coordinate_dependence':False,'candidate_requires_independent_exact_checker':True}
    store.put(native_task,'candidate_witness',0,result)
    return result

def run(knot,manifest,backend,verbose=False,**kwargs):
    """Fresh discovery; use a fresh database context for fair benchmarks."""
    if kwargs:raise ValueError('unsupported options '+str(kwargs))
    store=Store(DEFAULT_DB);trace=load(knot,manifest=manifest,max_states=None)
    Hstored=stored_operator(knot,'C');Astored=stored_operator(knot,'A')
    identity=versions(backend)
    design={'schema':'native-stored-A-geometric-residual-v1','knot':knot,'trace':trace,
            'stored_H':Hstored,'stored_A':Astored,'sources':source_hashes(),'native':identity}
    task=digest(design);store.put(task,'input',0,design)
    checked=store.slots(task,'checked_result')
    if checked:return store.get(task,'checked_result',checked[0])
    S=ForwardTrace(trace['U_polynomial_in_z'],trace['initial'])
    H=[sum(S.K(c)*S.q**e*S.s**j for b,j,e,c in Hstored['coefficients'] if b==i) for i in range(Hstored['order']+1)]
    target=S.observe(H)
    if not any(target):
        store.put(task,'left_multiple',0,['1'])
        return certify(knot,manifest=manifest,max_states=None)
    denominator=lcm([c.denominator() for c in S.T.list()]);Tp=matrix(S.B,S.T*denominator)
    def normalize(row):
        den=lcm([c.denominator() for c in row]);p=vector(S.B,[S.B(c*den) for c in row]);content=gcd(list(p))
        if not content:return p,S.K(1)
        return vector(S.B,[c//content for c in p]),S.K(content)/den
    current,scale=normalize(target);rows=[]
    for j in range(S.n+1):
        old=store.get(task,'orbit',j)
        if old is None:store.put(task,'orbit',j,{'row':list(map(str,current)),'scale':str(scale)})
        else:current=vector(S.B,old['row']);scale=S.K(old['scale'])
        rows.append(current);F=GF(1000003);independent=False
        for tv,sv in ((2,3),(3,2)):
            try:probe=matrix(F,[[c(tv,sv) for c in row] for row in rows]).transpose()
            except (ZeroDivisionError,ValueError):continue
            if probe.rank()==len(rows):independent=True;break
        report('native_residual_orbit_row',task=task,row=j,independent=independent,backend=backend)
        if not independent:
            candidate=witness(task,j,backend,store)
            path=immutable_export('native_orbit_candidate',candidate)
            with stage('native_candidate_exact_full_certification'):
                checked=certify(knot,manifest=manifest,witness=path,max_states=None)
            store.put(task,'checked_result',digest(candidate),checked)
            return checked
        if store.get(task,'orbit',j+1) is None:
            current,g=normalize(S.advance(current,Tp));scale=S.shift(scale)*g/denominator
    raise ArithmeticError('finite-state dependence not found')
