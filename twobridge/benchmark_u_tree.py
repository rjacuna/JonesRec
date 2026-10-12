"""Fresh, exact full-column/slide regressions of the branching U backend."""
import argparse,json,time
from pathlib import Path
from sage.all import binomial
from u_laurent_engine import compile_diagram,evaluate as sweep,to_legacy,encode
from u_tree_engine import evaluate as tree,VERSION
from u_optimized_pipeline import curve_for
from le_geometry import as_curve
from k811_longitude_first_jet import basis
from quantum_longitude import K,t,x,Y,y,SlideReducer
from skein_store import Store,digest
from annihilation_checks import implementation_manifest,preserve_sources
from trefoil_pipeline import ROOT
from figure_eight_pipeline import immutable_export

KNOTS={'3_1':(3,1),'4_1':(5,3),'5_1':(5,1),'5_2':(7,5)}

def run(knots,methods):
    store=Store(ROOT/'out/u_tree_benchmark.sqlite')
    design={'schema':'U-tree-benchmark-v1','version':VERSION,'knots':knots,'methods':methods,
            'attempt_ns':time.time_ns(),'implementation':implementation_manifest(),
            'timing':'fresh exact contractions; shared compiled diagram; compilation reported separately'}
    task=digest(design);preserve_sources(store,task,design['implementation']);store.put(task,'input',0,design)
    records=[]
    for knot in knots:
        p,b=KNOTS[knot];rank=(p+1)//2
        outputs={method:{} for method in ['sweep']+methods}
        def columns(name,maximum):
            for method in outputs:outputs[method][name]=[]
            for power in range(maximum+1):
                start=time.monotonic()
                spec,compilation=compile_diagram([as_curve(curve_for(p,b,name))]+basis(power),r3=200,beam=50)
                compile_seconds=time.monotonic()-start
                reference=None
                for method in outputs:
                    start=time.monotonic()
                    try:
                        value,stats=(sweep(spec,max_states=100000) if method=='sweep'
                                     else tree(spec,method=method,max_states=100000,max_pairs=2000000))
                    except RuntimeError as error:
                        row={'knot':knot,'diagram':name,'power':power,'method':method,'guarded':True,'error':str(error)}
                        store.put(task,'guarded',len(records),row);print('GUARDED',json.dumps(row),flush=True)
                        raise
                    elapsed=time.monotonic()-start
                    if reference is None:reference=value
                    else:assert value==reference,(knot,name,power,method)
                    poly=to_legacy(value);converted=Y(0)
                    for (a,bb,j),c in poly.dict().items():
                        converted+=K(c.numerator()(t))/K(c.denominator()(t))*x**(a+bb)*y**j
                    outputs[method][name].append(converted)
                    row={'knot':knot,'diagram':name,'power':power,'method':method,
                         'seconds':elapsed,'compile_seconds':compile_seconds,'stats':stats,
                         'exact_match':True,'output_sha256':digest(encode(value))}
                    records.append(row);store.put(task,'measurement',len(records),row)
                    print('BENCH',json.dumps(row),flush=True)
        columns('U',rank-1)
        count=max(0,max(c.degree() for c in outputs['sweep']['U'])-rank+1)
        if count:columns('left',int(count)-1);columns('right',int(count)-1)
        reference=None
        for method,polys in outputs.items():
            rows={rank+j:polys['right'][j]-polys['left'][j] for j in range(count)}
            result=SlideReducer(rank,rows).columns(polys['U'])
            if reference is None:reference=result
            else:assert result==reference,(knot,method,'full reduced U')
        store.put(task,'completed_knot',knot,{'all_U_core_slide_and_reduced_matrices_equal':True})
        print('PASS',knot,'full U/core/independent slides and reduced matrix',flush=True)
    result={'design':design,'measurements':records,'all_exact_comparisons_passed':True}
    store.put(task,'result',0,result)
    print('RECEIPT',immutable_export('U_tree_benchmark',result),flush=True)
    return result

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--knots',nargs='+',default=list(KNOTS))
    ap.add_argument('--methods',nargs='+',default=['greedy','balanced'])
    a=ap.parse_args();run(a.knots,a.methods)
