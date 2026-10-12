"""Find U using an isolated, chunk-checkpointed branching backend.

sage -python twobridge/run_u_tree.py --knot 4_1 --method block8 --verbose
This exports the full reduced geometric U, not a Jones annihilation proof.
"""
import argparse
from sage.all import BraidGroup,Knot,PolynomialRing,QQ
from skein_store import Store,digest
from annihilation_checks import implementation_manifest,preserve_sources
from annihilation_inputs import SMALL,convert_trace
from annihilation_trace import ForwardTrace
from certification_progress import attempt,stage
from figure_eight_pipeline import immutable_export
from trefoil_pipeline import ROOT
from u_tree_engine import evaluate,VERSION
from u_laurent_engine import compile_diagram,to_legacy
from u_optimized_pipeline import curve_for
from le_geometry import as_curve
from k811_longitude_first_jet import basis
from quantum_longitude import K,t,x,Y,y,SlideReducer
from u_support import writhe


def run(knot,method='window',max_states=100000,max_pairs=2000000,verbose=False):
    presentation,braid=SMALL[knot];p,b=presentation;rank=(p+1)//2
    store=Store(ROOT/'out/u_tree.sqlite')
    source=implementation_manifest()
    design={'version':VERSION,'knot':knot,'presentation':list(presentation),'method':method,
            'implementation':digest(source)}
    task=digest(design);preserve_sources(store,task,source);store.put(task,'input',0,design)
    dependencies={}
    with attempt(store,verbose,knot=knot,backend=VERSION):
        def columns(name,maximum):
            values=[];dependencies[name]=[]
            with stage(name+'_columns'):
                for power in range(maximum+1):
                    with stage('core_power',diagram=name,power=power):
                        spec,compiled=compile_diagram([as_curve(curve_for(p,b,name))]+basis(power),store,r3=200,beam=50)
                        child=digest({'parent':task,'compiled':compiled,'method':method})
                        value,stats=evaluate(spec,store,child,method,max_states,max_pairs,progress=verbose)
                        dependencies[name].append(child);poly=to_legacy(value);converted=Y(0)
                        for (a,bb,j),c in poly.dict().items():
                            converted+=K(c.numerator()(t))/K(c.denominator()(t))*x**(a+bb)*y**j
                        values.append(converted)
            return values
        U=columns('U',rank-1);count=max(0,int(max(c.degree() for c in U))-rank+1)
        rows={}
        if count:
            left=columns('left',count-1);right=columns('right',count-1)
            rows={rank+j:right[j]-left[j] for j in range(count)}
        with stage('slide_reduction'):
            mat=SlideReducer(rank,rows).columns(U)
            mat*=(-K(t)**3)**(-writhe(as_curve(curve_for(p,b,'U'))))
            raw=[[str(c) for c in row] for row in mat.rows()]
        with stage('handedness_calibration'):
            T=PolynomialRing(QQ,'t').fraction_field();tt=T.gen();delta=-tt**2-tt**-2
            initial=list(map(str,[delta**i for i in range(rank)]))
            jones=Knot(BraidGroup(max(map(abs,braid))+1)(list(braid))).colored_jones_polynomial(2)
            expected=sum(T(c)*tt**(-4*int(e)) for e,c in jones.dict().items());matches=[]
            for mirror in (False,True):
                candidate=convert_trace(raw,mirror);system=ForwardTrace(candidate,initial)
                C=system.prefix(2);q=tt**-4
                if C[0][0]+(q**2+q**-2-q-q**-1)*C[1][0]==expected:matches.append((mirror,candidate))
            if not matches:raise ValueError('independent handedness calibration failed')
        mirror,converted=matches[0]
        result={'schema':'geometric-inverse-Habiro-trace-input-v2','knot':knot,
                'presentation':list(presentation),'independent_braid':list(braid),'mirror':mirror,
                'handedness_ambiguous_at_J2':len(matches)>1,'U_polynomial_in_z':converted,
                'initial':initial,'q':'t^-4','dependencies':dependencies,'producer':task,
                'backend':VERSION,'method':method,'actual_J_annihilation_proved':False,
                'geometric_provenance_scope':'algebraic computation relative to existing framed geometric inputs; not an independent geometric proof'}
        store.put(task,'result',0,result)
        path=immutable_export('U_tree_trace_'+knot,result);print('COMPLETE',path,flush=True)
    return result

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--knot',choices=list(SMALL),required=True)
    ap.add_argument('--method',choices=['window','window12','block4','block8','greedy','balanced','product','state','statecost','sweep'],default='window')
    ap.add_argument('--max-states',type=int,default=100000);ap.add_argument('--max-pairs',type=int,default=2000000)
    ap.add_argument('--verbose',action='store_true');run(**vars(ap.parse_args()))
