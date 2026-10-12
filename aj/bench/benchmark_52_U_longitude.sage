"""Fresh-process exact U-only versus full longitude benchmark for 5_2.

Run with sage -python. The .sage suffix keeps adding this benchmark from
changing the broad Python source manifests of unrelated running producers.
The benchmark's own source is separately bound and archived in each receipt.
"""
import argparse,hashlib,json,os,subprocess,sys,time
from pathlib import Path
from sage.all import matrix,binomial,identity_matrix
from annihilation_checks import implementation_manifest,preserve_sources
from skein_store import Store,digest
from trefoil_pipeline import ROOT,encode_matrix
from figure_eight_pipeline import immutable_export
from le_geometry import peripheral,as_curve
from u_optimized_pipeline import laurent_columns,curve_for
from u_laurent_engine import F
from quantum_longitude import K,t,Y,SlideReducer,oriented_longitude,FM,semilinear_apply,eigenvalue_extension
from u_support import writhe
from parallel_backend import parallel
from certification_progress import attempt,stage

REFERENCE=ROOT/'aj/data/twist52_quantum_longitude_071db4f22c9015cb.json'
SCRIPT=Path(__file__).resolve()


def case(variant,label):
    path=ROOT/'out/benchmark_52_U_longitude'/label/'facts.sqlite'
    if path.exists():raise ValueError('fresh benchmark requires a new explicit label; existing facts are retained')
    store=Store(path);source=SCRIPT.read_text();manifest=implementation_manifest()
    design={'schema':'52-U-vs-longitude-v1','variant':variant,'label':label,'presentation':[7,5],
            'rank':4,'r3':200,'beam':50,'workers':1,'state_limit':None,
            'implementation':manifest,'benchmark_source_sha256':hashlib.sha256(source.encode()).hexdigest(),
            'reference_sha256':digest(json.loads(REFERENCE.read_text()))}
    task=digest(design);store.put(task,'input',0,design);store.put(task,'benchmark_source',0,source)
    preserve_sources(store,task,manifest);reference=json.loads(REFERENCE.read_text())
    records=[];facts={};timing={}
    def timed(name,compute):
        started=time.perf_counter();cpu=time.process_time()
        with stage(name):value=compute()
        row={'stage':name,'wall_seconds':time.perf_counter()-started,'cpu_seconds':time.process_time()-cpu}
        records.append(row);store.event(task,'measurement',**row)
        print('MEASUREMENT '+json.dumps(row,sort_keys=True),flush=True)
        return value
    def columns(name,maximum):
        points=peripheral(7,5,1)[0] if name=='V' else curve_for(7,5,name)
        colored,dependencies=laurent_columns(points,maximum,store,None,r3=200,beam=50,progress=True)
        converted=[]
        for value in colored:
            converted.append(Y(sum(K(c.numerator()(t))/K(c.denominator()(t))*K.gen(1)**(a+b)*Y.gen()**j
                                   for (a,b,j),c in F.P(value).dict().items())))
        powers=[]
        for j,value in enumerate(converted):
            powers.append(value-sum((-1)**k*binomial(j-k,k)*powers[j-2*k] for k in range(1,j//2+1)))
        stats=[]
        for j,dependency in enumerate(dependencies):
            result=store.get(dependency,'result',0)
            compiled=store.get(store.get(dependency,'input',0)['compilation'],'diagram',0)
            stats.append({'core_power':j,'crossings':len(compiled['order']),**result['stats']})
        facts[name]={'dependencies':dependencies,'columns':len(powers),'unreduced_degrees':[int(p.degree()) for p in powers],
                     'evaluations':stats,'polynomials':list(map(str,powers))}
        return powers
    with attempt(store,True,knot='5_2',variant=variant),parallel(1):
        started=time.perf_counter();cpu=time.process_time()
        values={'U':timed('U_columns',lambda:columns('U',3))}
        if variant=='full':values['V']=timed('V_columns',lambda:columns('V',3))
        maximum=max(int(p.degree()) for ps in values.values() for p in ps);count=max(0,maximum-3)
        left=timed('left_slide_columns',lambda:columns('left',count-1)) if count else []
        right=timed('right_slide_columns',lambda:columns('right',count-1)) if count else []
        rows={4+j:right[j]-left[j] for j in range(count)}
        def reduce():
            reducer=SlideReducer(4,rows);output={}
            for name,polynomials in values.items():
                slope=int(name=='V');points=peripheral(7,5,slope)[0]
                framing=int(writhe(as_curve(points)))+slope
                if framing!=reference['surface_framing_exponents'][name]:raise ValueError('framing conventions differ')
                output[name]=reducer.columns(polynomials)*(-K(t)**3)**(-framing)
            return output
        reduced=timed('slide_reduction_and_framing',reduce)
        D=timed('oriented_longitude',lambda:oriented_longitude(reduced['U'],reduced['V'],trace_sign=-1,boundary_sign=-1)) if variant=='full' else None
        total={'wall_seconds':time.perf_counter()-started,'cpu_seconds':time.process_time()-cpu}
        store.event(task,'total_measurement',**total)
        # Exact verification is outside the construction timing, identical
        # reference and conventions for both variants. No stored A/H is used.
        def verify():
            for name,A in reduced.items():assert A==matrix(K,reference[name]),name+' matrix mismatch'
            for degree,row in rows.items():assert row==Y(reference['slide_rows'][str(degree)])
            if D is not None:
                assert D==matrix(FM,reference['geometric_skein_D'])
                inverse=reduced['U'].apply_map(lambda c:eigenvalue_extension(c,-1))-D
                assert inverse==matrix(FM,reference['geometric_skein_inverse'])
                for A,B,sign in ((D,inverse,-1),(inverse,D,1)):
                    actual=matrix(FM,4,4,lambda i,j:semilinear_apply(A,B.column(j),sign)[i])
                    assert actual==identity_matrix(FM,4)
            return True
        timed('exact_verification',verify)
        mathematical={'design':design,'diagram_families':facts,'maximum_unreduced_degree':maximum,
                      'slide_rows_per_side':count,'diagram_count':sum(d['columns'] for d in facts.values()),
                      'reduced_matrices':{name:encode_matrix(A) for name,A in reduced.items()},
                      'longitude':encode_matrix(D) if D is not None else None,'all_exact_checks_passed':True,
                      'actual_J_annihilation_claimed':False}
        store.put(task,'mathematical_result',0,mathematical)
        result={'mathematics':mathematical,'measurements':records,'construction_total':total,
                'timing_scope':'fresh Sage process and database per variant; imports and exact verification excluded; unrelated 6_3/8_11 jobs remain running',
                'benchmark_source':source}
        receipt=immutable_export('benchmark_52_U_longitude_case',result)
        print('CASE_RECEIPT',receipt,flush=True)
        return result


def run(label):
    results=[]
    # Reverse the order in the second round; source and geometry are unchanged.
    for i,variant in enumerate(('U','full','full','U')):
        case_label=label+'-'+str(i)+'-'+variant
        directory=ROOT/'out/benchmark_52_U_longitude'/case_label;directory.mkdir(parents=True,exist_ok=True)
        logfile=directory/'process.log'
        with logfile.open('xb') as output:
            done=subprocess.run([sys.executable,str(SCRIPT),'--case',variant,'--label',case_label],
                                cwd=ROOT,stdin=subprocess.DEVNULL,stdout=output,stderr=subprocess.STDOUT)
        if done.returncode:raise RuntimeError('benchmark case failed; see '+str(logfile))
        lines=logfile.read_text().splitlines();path=Path(next(line[len('CASE_RECEIPT '):] for line in reversed(lines) if line.startswith('CASE_RECEIPT ')))
        result=json.loads(path.read_text());results.append({'receipt':str(path.relative_to(ROOT)),'result':result})
        print('CASE_FINISHED',variant,json.dumps(result['construction_total']),flush=True)
    matrices=[r['result']['mathematics']['reduced_matrices']['U'] for r in results]
    assert all(A==matrices[0] for A in matrices)
    summary={'schema':'52-U-vs-longitude-summary-v1','cases':results,'U_matrices_match_across_all_cases':True,
             'all_exact_checks_passed':all(r['result']['mathematics']['all_exact_checks_passed'] for r in results)}
    print('SUMMARY_RECEIPT',immutable_export('benchmark_52_U_longitude',summary),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--case',choices=['U','full']);p.add_argument('--label',required=True)
    args=p.parse_args()
    case(args.case,args.label) if args.case else run(args.label)
