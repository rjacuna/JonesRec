"""Record source and fixed Ahat sizes, retaining all support guards.

Run compression uses recoupling inverse cancellation, not a knot-specific
closed form. This audit is preparation for a source certificate, not AnnAll.
"""
import sys,json,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'aj'))
from pretty import load
from knot_sum import Compiler,serialize
from knot_hypergeom import Term

WORDS={'5_2':[2,2,-1,-1,2],'8_11':[2,2,-1,2,2,-1,-1,2]}

def audit(knot):
    start=time.perf_counter();word=WORDS[knot];u,_=load(knot,'A')
    report=dict(knot=knot,kind='A',order=max(b for b,j,e in u),operator_terms=len(u),ann_all_proved=False,sources={})
    out=ROOT/'out/holonomic_source';out.mkdir(parents=True,exist_ok=True)
    for collapse,support in ((False,False),(True,False),(True,True)):
        root=Compiler().compile(word,4,collapse_runs=collapse,simplify_support=support);t=Term(root).unit_lattice()
        _,parts=t.ratio_factors('n',1);data=serialize(root)
        name='reduced' if support else 'fused' if collapse else 'plain'
        data.update(knot=knot,word=word,strands=4,closure='plat',collapse_runs=collapse,simplify_support=support,
                    python_to_lean_source_identification_proved=False)
        (out/(knot+'_J_'+name+'_source.json')).write_text(json.dumps(data,indent=2)+'\n')
        report['sources'][name]=dict(nodes=len(data['nodes']),summation_variables=t.names[1:],
                                    color_shift_factorial_changes=len(parts))
    report['seconds']=time.perf_counter()-start
    (out/(knot+'_A_source_audit.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2),flush=True)
    return report

if __name__=='__main__':
    for knot in sys.argv[1:] or ['5_2','8_11']: audit(knot)
