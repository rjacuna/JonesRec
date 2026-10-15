"""Experimental exact sharing of equal frontier polynomials.

Identical polynomials feeding the same target and monomial shift are combined
before coefficient expansion. Template additions count toward the work total;
hashing/sorting and extra template memory do not, and can affect runtime.
"""
import structural_burden as B
from structural_burden import U,G

def step(states, v, edges, done, observe=None):
    """Exact shared transition; inputs are never mutated.

    ``observe`` receives monotone raw slot and arithmetic counters. A caller
    can expand its budgets or interrupt without publishing a partial layer.
    """
    groups={};polys=[];identities={};factors={};prep=0;work=0
    oldslots=sum(map(len,states.values()))
    for key,value in states.items():
        frozen=tuple(sorted(value.items()))
        if frozen not in identities:identities[frozen]=len(polys);polys.append(value)
        ident=identities[frozen]
        for exponent,pair in B.PAIRS:
            target,loops=G.step_match(key,v,pair,edges,done);lk=tuple(loops)
            if lk not in factors:factors[lk]=B.quotient(G.factor_loops(loops).d)
            for (a,b,c,d),coeff in factors[lk].items():
                label=(target,ident,(a+exponent,b,c,d));groups[label]=groups.get(label,0)+coeff;prep+=1
    new={};raw=0
    for (target,ident,(aa,bb,cc,dd)),factor in groups.items():
        if not factor:continue
        dst=new.setdefault(target,{})
        for (a,b,c,d),coeff in polys[ident].items():
            m=(a+aa,b+bb,c+cc,d+dd)
            if m not in dst:raw+=1
            dst[m]=dst.get(m,0)+coeff*factor;work+=1
        if observe:observe(oldslots+raw,work+prep)
    row={'states':len(states),'unique_polynomials':len(polys),'template_updates':prep,
         'application_updates':work,'live_slots':oldslots+raw}
    return {k:{m:c for m,c in p.items() if c} for k,p in new.items() if any(p.values())},row

def audit(spec):
    edges=U.edges_of(spec);states={():{(0,0,0,0):1}};done=set();updates=0;prep=0;peak=1;trace=[]
    for v in spec['order']:
        states,row=step(states,v,edges,done)
        peak=max(peak,row.pop('live_slots'));trace.append(row)
        done.add(v);updates+=row['application_updates'];prep+=row['template_updates']
    assert set(states)<={()}
    out=states.get((),{})
    for factor in [B.quotient(U.decode(spec['factor'])),B.quotient(G.factor_loops(spec['loops']).d)]:updates+=len(out)*len(factor);out=U.multiply(out,factor)
    return out,{'application_updates':updates,'template_updates':prep,'total_updates_including_templates':updates+prep,'peak_frontier_monomial_slots':peak,'trace':trace,'extra_interning_and_template_memory_measured':False}
