"""Experimental per-connectivity smoothing-stencil coalescence.

Counts template coefficient additions as well as application multiply-adds.
No production evaluator is modified.
"""
import time
import structural_burden as B
from structural_burden import U,G

def audit(spec):
    edges=U.edges_of(spec);states={():{(0,0,0,0):1}};done=set();updates=0;preparation=0;peak=1;trace=[]
    for v in spec['order']:
        new={};raw=0;work=0;prep=0;factors={}
        for key,value in states.items():
            stencil={}
            for exponent,pair in B.PAIRS:
                target,loops=G.step_match(key,v,pair,edges,done);lk=tuple(loops)
                if lk not in factors:factors[lk]=B.quotient(G.factor_loops(loops).d)
                for (a,b,c,d),coeff in factors[lk].items():
                    m=(a+exponent,b,c,d);label=(target,m);stencil[label]=stencil.get(label,0)+coeff;prep+=1
            for (target,(aa,bb,cc,dd)),fc in stencil.items():
                if not fc:continue
                dst=new.setdefault(target,{})
                for (a,b,c,d),coeff in value.items():
                    m=(a+aa,b+bb,c+cc,d+dd)
                    if m not in dst:raw+=1
                    dst[m]=dst.get(m,0)+coeff*fc;work+=1
        peak=max(peak,sum(map(len,states.values()))+raw)
        states={k:{m:c for m,c in p.items() if c} for k,p in new.items() if any(p.values())};done.add(v);updates+=work;preparation+=prep;trace.append({'application_updates':work,'template_updates':prep})
    assert set(states)<={()}
    out=states.get((),{})
    for factor in [B.quotient(U.decode(spec['factor'])),B.quotient(G.factor_loops(spec['loops']).d)]:updates+=len(out)*len(factor);out=U.multiply(out,factor)
    return out,{'application_updates':updates,'template_updates':preparation,'total_updates_including_templates':updates+preparation,'peak_live_monomial_slots':peak,'trace':trace,'scope':'frontier slots only; excludes extra stencil dictionaries, shared loop-factor construction and connectivity costs'}
