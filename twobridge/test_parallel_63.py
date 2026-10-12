"""Exact 6_3 parallel-backend regression with durable bounded frontiers.

A guarded frontier comparison is a partial calculation, not a completed U
matrix or an annihilation certificate. All parameters remain symbolic.
"""
import argparse,json,re,time
from pathlib import Path
from sage.all import QQ,PolynomialRing
from parallel_backend import parallel,ordered_map
from skein_store import Store,digest
from skein_checkpoints import load_frontier
from certification_progress import attempt,stage
from annihilation_checks import implementation_manifest,preserve_sources
from u_optimized_pipeline import curve_for,fused_trace
from u_laurent_engine import compile_diagram,evaluate,encode
from le_geometry import as_curve
from annihilation_inputs import stored_operator
from annihilation_division_crt import reconstruct_division,exact_product_with_remainder
from ore_crt_division import product,divide
from u_moment_engine import compile_curve,evaluate as moment
from figure_eight_pipeline import immutable_export
from trefoil_pipeline import ROOT


def state_guard(error):
    """Do not hide an unrelated failure in an aggregate worker exception."""
    message=str(error)
    guard='RuntimeError: Laurent state guard; complete frontier saved'
    if message=='Laurent state guard; complete frontier saved':return True
    items=re.findall(r'^item \d+ ([^\n]+)',message,re.MULTILINE)
    # The first item follows the aggregate's preamble on the same line.
    first=re.search(r'^parallel columns failed: item \d+ ([^\n]+)',message)
    if first:items.insert(0,first.group(1))
    return bool(items) and all(item==guard for item in items)


def mathematical_result(result):
    """Timings are append-only observations, not immutable cached facts."""
    return dict(result,measurements=[{k:v for k,v in row.items() if k!='seconds'}
                                     for row in result['measurements']])


def frontier(store,task):
    slots=store.slots(task,'laurent_frontier')
    if not slots:raise ValueError('no durable frontier')
    layer=max(map(int,slots));record=store.get(task,'laurent_frontier',layer)
    states=load_frontier(store,task,record)
    canonical=[[list(key),encode(poly)] for key,poly in sorted(states.items())]
    return states,{'layer':layer,'states':len(states),'terms':sum(map(len,states.values())),
                   'sha256':digest(canonical),'peak_states':record['peak']}


def run(max_states=None,workers=(1,2,4),db_dir=None):
    root=Path(db_dir) if db_dir else ROOT/'out/parallel_63';root.mkdir(parents=True,exist_ok=True)
    store=Store(root/'observations.sqlite');source=implementation_manifest()
    design={'schema':'parallel-63-regression-v2','presentation':[13,5],
            'max_states':max_states,'workers':list(workers),'implementation':source}
    task=digest(design);store.put(task,'input',0,design);preserve_sources(store,task,source)
    records=[]
    def record(value):
        records.append(value);store.event(task,'measurement',**value)
        print('RESULT '+json.dumps(value,sort_keys=True),flush=True)
    with attempt(store,True,knot='6_3',purpose='parallel backend regression'):
        points=curve_for(13,5,'U')
        spec,compilation=compile_diagram([as_curve(points)],store,r3=200,beam=50)
        states_ref=None;prefix_ref=None
        for count in workers:
            child=Store(root/('frontier-'+str(count)+'.sqlite'))
            key=digest({'schema':'63-exact-U0-frontier-test-v1','compilation':compilation})
            started=time.perf_counter();completed=False
            with stage('frontier_test',workers=count),parallel(count,['frontier']):
                try:value,stats=evaluate(spec,child,key,max_states=max_states,progress=True)
                except RuntimeError as error:
                    if not state_guard(error):raise
                else:completed=True
            seconds=time.perf_counter()-started
            states,data=frontier(child,key)
            if states_ref is None:states_ref=states;prefix_ref=data
            else:assert states==states_ref and data['layer']==prefix_ref['layer']
            record(dict(work='frontier',workers=count,seconds=seconds,completed=completed,
                        total_layers=len(spec['order']),exact_match=True,**data))
        # Independent symbolic-prime workers test the same bounded geometric
        # calculation. A guarded image is compared against the integral
        # frontier, never presented as a full CRT reconstruction.
        primes=[536870909,536870879,536870869,536870849]
        prime_reference=None
        for count in workers:
            child=Store(root/('primes-'+str(count)+'.sqlite'))
            def image(prime):
                key=digest({'schema':'63-symbolic-prime-frontier-v1','compilation':compilation,'prime':prime})
                try:evaluate(spec,child,key,prime=prime,max_states=max_states)
                except RuntimeError as error:
                    if not state_guard(error):raise
                _,data=frontier(child,key)
                return key,data
            started=time.perf_counter()
            with stage('symbolic_prime_test',workers=count),parallel(count,['primes']):
                images=ordered_map('primes',image,primes,key=compilation)
            seconds=time.perf_counter()-started
            hashes=[]
            for prime,(key,data) in zip(primes,images):
                actual,_=frontier(child,key)
                assert data['layer']==prefix_ref['layer'],'prime support changed stopping layer'
                expected={k:{m:c%prime for m,c in poly.items() if c%prime} for k,poly in states_ref.items()}
                expected={k:p for k,p in expected.items() if p}
                assert actual==expected,'symbolic prime frontier differs from exact integral reduction'
                hashes.append(data['sha256'])
            if prime_reference is None:prime_reference=hashes
            else:assert hashes==prime_reference
            record({'work':'symbolic_prime_frontiers','workers':count,'seconds':seconds,
                    'layer':prefix_ref['layer'],'prime_count':len(primes),'exact_match':True,
                    'full_CRT_reconstruction':False,'sha256':digest(hashes)})
        del states_ref
        # Attempt the whole U/slides pipeline. A guard is an explicitly
        # reported scalability limit, and all completed work stays durable.
        full_reference=None;full_completed=False
        for count in (1,2):
            child=Store(root/('full-'+str(count)+'.sqlite'));started=time.perf_counter()
            with stage('full_U_attempt',workers=count),parallel(count):
                try:raw,dependencies=fused_trace(13,5,child,max_states,backend='laurent')
                except RuntimeError as error:
                    if not state_guard(error):raise
                    record({'work':'full_U','workers':count,'seconds':time.perf_counter()-started,
                            'completed':False,'guard':'Laurent state guard','annihilation_claimed':False})
                else:
                    h=digest(raw)
                    if full_reference is None:full_reference=h
                    else:assert h==full_reference
                    full_completed=True
                    record({'work':'full_U','workers':count,'seconds':time.perf_counter()-started,
                            'completed':True,'sha256':h,'exact_match':True,'annihilation_claimed':False})
        # Actual 6_3 dual pairings; these do not evaluate the Jones color or t.
        diagram,_=compile_curve(points,store)
        nodes=[(1,0),(1,1),(2,0),(2,1)]
        moment_ref=None
        for count in workers:
            def node(labels):return str(moment(diagram,*labels,method='bilinear')[0])
            started=time.perf_counter()
            with stage('moment_nodes_test',workers=count),parallel(count,['moments']):
                values=ordered_map('moments',node,nodes,key=digest(diagram))
            if moment_ref is None:moment_ref=values
            else:assert values==moment_ref
            record({'work':'moment_nodes','workers':count,'seconds':time.perf_counter()-started,
                    'nodes':nodes,'exact_match':True,'sha256':digest(values),'full_interpolation':False})
        with parallel(2,['bilinear']):pivotal=moment(diagram,2,1,method='bilinear')[0]
        assert str(pivotal)==moment_ref[3]
        record({'work':'pivotal_halves','workers':2,'exact_match':True})
        # Actual stored A, constructed left multiple with a known NONZERO
        # remainder. This is an algebraic oracle, not a membership proof.
        B=PolynomialRing(QQ,names=('q','x'));K=B.fraction_field();q,x=map(K,B.gens())
        stored=stored_operator('6_3','A')
        A=[sum(K(c)*q**(e-j)*x**j for k,j,e,c in stored['coefficients'] if k==i)
           for i in range(stored['order']+1)]
        R=[q*x+1,(q+x)/(x+1),q**2*x**2+2];P=product(R,A);P[0]+=1
        algebra_ref=None
        for count in workers:
            child=Store(root/('division-'+str(count)+'.sqlite'));started=time.perf_counter()
            with stage('Ore_and_Wang_test',workers=count),parallel(count):
                ordinary=product(R,A);Q,rem=divide(P,A)
                assert Q==R and rem[0]==1 and not any(rem[1:])
                assert exact_product_with_remainder(P,A,Q,rem)
                assert not exact_product_with_remainder(P,A,Q,[K(0)]*len(rem))
                lifted,left=reconstruct_division(P,A,child,task)
                assert lifted==Q and left==rem
            value=list(map(str,ordinary+Q+rem));h=digest(value)
            if algebra_ref is None:algebra_ref=h
            else:assert h==algebra_ref
            record({'work':'Ore_and_Wang','workers':count,'seconds':time.perf_counter()-started,
                    'stored_A_revision':stored['revision'],'exact_match':True,'sha256':h,
                    'constructed_arithmetic_oracle_not_annihilation_proof':True})
    assert implementation_manifest()==source,'sources changed during regression'
    result={'design':design,'measurements':records,'all_completed_comparisons_passed':True,
            'full_U_completed':full_completed,'full_6_3_annihilation_proved':False,
            'guarded_prefixes_are_not_full_matrix_certificates':True}
    store.put(task,'result',0,mathematical_result(result))
    print('RECEIPT',immutable_export('parallel_63_backend',result),flush=True)
    return result

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--max-states',type=int,default=None)
    p.add_argument('--workers',nargs='+',type=int,default=[1,2,4]);p.add_argument('--db-dir');a=p.parse_args()
    run(a.max_states,a.workers,a.db_dir)
