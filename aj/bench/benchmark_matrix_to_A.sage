"""Fresh exact certification from existing U or longitude; no matrix rebuild.

Use sage -python. Source is explicitly archived; the .sage suffix leaves
broad Python source manifests of unrelated running producers unchanged.
"""
import argparse,hashlib,json,os,subprocess,sys,time
from pathlib import Path
from sage.all import QQ,PolynomialRing,matrix,vector,Knot,BraidGroup
from trefoil_pipeline import ROOT
from skein_store import Store,digest
from annihilation_checks import implementation_manifest,preserve_sources
from annihilation_inputs import stored_operator,convert_trace,SMALL
from annihilation_trace import ForwardTrace
from figure_eight_pipeline import immutable_export
from quantum_longitude import FM,M,tm,semilinear_apply
from parallel_backend import parallel,database
from certification_progress import attempt,stage
from newton_trace_intertwiner import orbit_nonzero

SCRIPT=Path(__file__).resolve()
INPUTS={'4_1':'figure_eight_quantum_longitude_9b113af04bc78243.json',
        '5_2':'twist52_quantum_longitude_071db4f22c9015cb.json'}


def case(knot,route,label):
    directory=ROOT/'out/benchmark_matrix_to_A'/label;directory.mkdir(parents=True,exist_ok=True)
    db=directory/'facts.sqlite'
    if db.exists():raise ValueError('fresh case requires an unused explicit label; existing history retained')
    source=json.loads((ROOT/'aj/data'/INPUTS[knot]).read_text())
    A=stored_operator(knot,'A');H=stored_operator(knot,'C')
    manifest=implementation_manifest();code=SCRIPT.read_text();store=Store(db)
    design={'schema':'matrix-to-stored-A-benchmark-v1','knot':knot,'route':route,
            'label':label,'matrix_source':INPUTS[knot],'matrix_source_sha256':digest(source),
            'stored_A':A,'stored_H':H if route=='U' else None,'workers':1,
            'implementation':manifest,'benchmark_source_sha256':hashlib.sha256(code.encode()).hexdigest(),
            'matrices_are_inputs_not_recomputed':True,'historical_certificate_reuse':False}
    task=digest(design);store.put(task,'input',0,design);store.put(task,'benchmark_source',0,code)
    preserve_sources(store,task,manifest)
    records=[];blocked=[]
    def forbidden(*args,**kwargs):
        blocked.append('matrix generation called')
        raise AssertionError('benchmark forbids recomputing U or longitude matrices')
    # Protect the actual entry points, including built-in cached geometry adapters.
    import annihilation_inputs,u_optimized_pipeline,u_laurent_engine,figure_eight_c_trace_solution,twist52_c_trace_solution,quantum_longitude
    annihilation_inputs.fused_trace=forbidden;u_optimized_pipeline.fused_trace=forbidden
    u_optimized_pipeline.laurent_columns=forbidden;u_optimized_pipeline.moment_columns=forbidden
    u_laurent_engine.compile_diagram=forbidden;u_laurent_engine.evaluate=forbidden
    figure_eight_c_trace_solution.load_trace=forbidden;twist52_c_trace_solution.load_trace=forbidden
    quantum_longitude.oriented_longitude=forbidden
    def timed(name,compute):
        start=time.perf_counter();cpu=time.process_time()
        with stage(name):value=compute()
        row={'stage':name,'wall_seconds':time.perf_counter()-start,'cpu_seconds':time.process_time()-cpu}
        store.event(task,'measurement',**row);records.append(row)
        print('MEASUREMENT '+json.dumps(row,sort_keys=True),flush=True)
        return value
    with attempt(store,True,knot=knot,route=route),database(db),parallel(1):
        start=time.perf_counter();cpu=time.process_time()
        if route=='U':
            def prepare():
                T=PolynomialRing(QQ,'t').fraction_field();tt=T.gen();delta=-tt**2-tt**-2
                initial=[str(delta**i) for i in range(len(source['U']))]
                mirror=knot=='5_2';U=convert_trace(source['U'],mirror)
                p,braid=SMALL[knot]
                ordinary=Knot(BraidGroup(max(map(abs,braid))+1)(braid)).colored_jones_polynomial(2)
                expected=sum(T(c)*tt**(-4*int(e)) for e,c in ordinary.dict().items())
                S=ForwardTrace(U,initial);prefix=S.prefix(2);q=tt**-4
                if prefix[0][0]+(q**2+q**-2-q-q**-1)*prefix[1][0]!=expected:
                    raise ValueError('independent handedness calibration failed')
                trace={'schema':'geometric-inverse-Habiro-trace-input-v2','knot':knot,'presentation':p,
                       'independent_braid':braid,'mirror':mirror,'U_polynomial_in_z':U,'initial':initial,
                       'q':'t^-4','dependencies':{'archived_matrix_sha256':digest(source)},
                       'geometric_provenance_scope':'exact algebraic certificate relative to supplied archived geometric matrix'}
                path=directory/'trace.json';path.write_text(json.dumps(trace,sort_keys=True,indent=2)+'\n')
                return path
            trace_path=timed('U_conversion_and_independent_handedness',prepare)
            import automate_stored_annihilation as driver
            # The fresh store contains no H certificates or orbit witnesses.
            # Pin operator revisions across this potentially long benchmark.
            import certify_stored_annihilation as checker
            original_driver=driver.stored_operator;original_checker=checker.stored_operator
            def pinned(k,kind,*args,**kwargs):
                if k!=knot:raise ValueError('unexpected knot')
                return A if kind=='A' else H
            driver.stored_operator=pinned;checker.stored_operator=pinned
            try:certificate=timed('complete_U_to_A_certificate',lambda:driver.run(knot,manifest=str(trace_path),verbose=True))
            finally:driver.stored_operator=original_driver;checker.stored_operator=original_checker
            if not certificate.get('stored_A_in_Ann_J'):raise ValueError('missing final checked A certificate')
            details={'H_multiplier_order':certificate['H_certificate']['R_order'],
                     'Jones_multiplier_order':certificate['A_certificate']['R_order'],
                     'certificate':certificate}
        else:
            def normalize():
                # These are the already handedness-transported oriented longitude
                # matrices. Only the known forward Jones normalization is applied.
                D=matrix(FM,source['skein_D'])
                ratio=-(tm**-2*M-tm**2/M)/(M-1/M)
                E=D/ratio
                if E!=matrix(FM,source['reduced_E']):raise ValueError('forward normalization differs from source')
                return E
            E=timed('longitude_to_forward_Jones_action',normalize)
            rank=E.nrows()
            coefficients=[sum(FM(c)*tm**(-4*(e-j))*M**(2*j)
                              for b,j,e,c in A['coefficients'] if b==i) for i in range(A['order']+1)]
            def residual():
                state=vector(FM,[1]+[0]*(rank-1));out=vector(FM,rank);orbit=[]
                for i,c in enumerate(coefficients):
                    store.put(task,'empty_orbit',i,list(map(str,state)));orbit.append(list(map(str,state)))
                    out+=c*state
                    if i+1<len(coefficients):state=semilinear_apply(E,state,-1)
                if out:raise ValueError('stored A does not annihilate the actual empty-skein orbit')
                return {'orbit':orbit,'residual':list(map(str,out))}
            orbit=timed('stored_A_empty_skein_orbit_and_exact_zero',residual)
            def regularity():
                T=PolynomialRing(QQ,'t').fraction_field();tt=T.gen()
                P=PolynomialRing(T,'s');F=P.fraction_field();s=F.gen()
                # N=k+1 >= 1, M=t^(-2N)=t^-2*s, s=t^(-2k).
                def convert(c):
                    c=FM(c)
                    def coefficient(a):
                        def polynomial(p):return sum(F(v)*(tt**-2*s)**j for j,v in enumerate(p.list()))
                        return polynomial(a.numerator())/polynomial(a.denominator())
                    def sub(p):return sum(coefficient(a)*tt**i for i,a in enumerate(p.list()))
                    return F(sub(c.numerator()))/sub(c.denominator())
                unique={str(c):c for c in E.list()+coefficients}
                result={}
                for name,c in unique.items():
                    value=convert(c);result[name]=orbit_nonzero(value.denominator(),-2)
                return result
            guards=timed('all_positive_colors_coefficient_regularity',regularity)
            certificate={'schema':'stored-A-direct-longitude-certificate-v1','knot':knot,'stored_A':A,
                         'matrix_source_sha256':digest(source),'forward_action':[[str(c) for c in row] for row in E.rows()],
                         'operator_coefficients':list(map(str,coefficients)),'empty_skein':orbit,'regularity':guards,
                         'stored_A_in_Ann_J':True,'no_left_factor_cancelled':True,'minimality_claimed':False,
                         'lean_certified':False,'geometric_kernel_evaluation_is_input_assumption':True,
                         'proof':'The supplied independently identified longitude action represents the boundary action on the skein module. The normalized action E gives forward Jones shifts. The exact identity sum_i A_i sigma-longitude^i(empty)=0 lies in the localized peripheral kernel. Pairing with every solid-torus color gives A J=0. Coefficient orbit certificates rule out denominator poles at every positive color N=k+1. No left factor is cancelled.'}
            store.put(task,'checked_longitude_certificate',0,certificate)
            details={'certificate':certificate}
        total={'wall_seconds':time.perf_counter()-start,'cpu_seconds':time.process_time()-cpu}
        store.event(task,'total_measurement',**total)
        if blocked:raise AssertionError('matrix regeneration was attempted')
        if implementation_manifest()!=manifest:raise ValueError('producer sources changed during benchmark')
        result={'design':design,'details':details,'measurements':records,'total':total,
                'stored_A_in_Ann_J':True,'matrix_generation_calls':0,'fresh_certificate_database':True,
                'timing_scope':'all steps from loaded matrix through exact certification included; imports/source archival excluded; other jobs remain running',
                'benchmark_source':code}
        store.put(task,'checked_benchmark',0,{'stored_A_in_Ann_J':True,'matrix_generation_calls':0,
                                             'certificate_sha256':digest(certificate)})
        target=immutable_export('benchmark_matrix_to_A_case',result)
        print('CASE_RECEIPT',target,flush=True)
        return result


def run(label):
    results=[]
    for knot,route in [('4_1','L'),('4_1','U'),('5_2','L'),('5_2','U')]:
        child=label+'-'+knot+'-'+route
        directory=ROOT/'out/benchmark_matrix_to_A'/child;directory.mkdir(parents=True,exist_ok=True)
        log=directory/'process.log'
        with log.open('xb') as output:
            done=subprocess.run([sys.executable,str(SCRIPT),'--knot',knot,'--route',route,'--label',child],
                                cwd=ROOT,stdin=subprocess.DEVNULL,stdout=output,stderr=subprocess.STDOUT)
        if done.returncode:raise RuntimeError('certificate benchmark failed; see '+str(log))
        lines=log.read_text().splitlines();path=Path(next(line[len('CASE_RECEIPT '):] for line in reversed(lines) if line.startswith('CASE_RECEIPT ')))
        result=json.loads(path.read_text());results.append({'receipt':str(path.relative_to(ROOT)),'result':result})
        print('CASE_FINISHED',knot,route,json.dumps(result['total']),flush=True)
    summary={'schema':'matrix-to-stored-A-benchmark-summary-v1','cases':results,
             'all_four_actual_stored_A_certificates_passed':all(r['result']['stored_A_in_Ann_J'] for r in results),
             'matrix_generation_calls':sum(r['result']['matrix_generation_calls'] for r in results)}
    print('SUMMARY_RECEIPT',immutable_export('benchmark_matrix_to_A',summary),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--knot',choices=INPUTS);p.add_argument('--route',choices=['U','L']);p.add_argument('--label',required=True)
    a=p.parse_args()
    if bool(a.knot)!=bool(a.route):p.error('--knot and --route must be supplied together')
    case(a.knot,a.route,a.label) if a.knot else run(a.label)
