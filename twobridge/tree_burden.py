"""Capped exact merged-ring audit of existing binary contraction plans.

Scalar counts include sparse products and separate destination accumulation.
This is a research audit, not a change to u_tree_engine or production stores.
"""
import structural_burden as B
from structural_burden import U,G
import u_tree_engine as T

def audit(spec,method='greedy',cap=47686,work_cap=2000000):
    steps,root=T.plan(spec,method);edges=T.diagram_edges(spec);tables={};regions={};updates=0;peak=1
    def addwork(n):
        nonlocal updates
        updates+=n
        if updates>work_cap:raise RuntimeError(f'tree work budget exceeded: {updates}>{work_cap}')
    def mult(a,b):addwork(len(a)*len(b));return U.multiply(a,b)
    def observe(table):
        nonlocal peak
        live=sum(sum(map(len,t.values())) for t in tables.values())+sum(map(len,table.values()));peak=max(peak,live)
        if live>cap:raise RuntimeError(f'tree slot budget exceeded: {live}>{cap}')
    def clean(table):return {k:{m:c for m,c in p.items() if c} for k,p in table.items() if any(p.values())}
    for v in range(len(spec['order'])):
        table={};selfedges=[e for e in edges if e[0]//4==v and e[1]//4==v]
        for exponent,pair in B.PAIRS:
            key=tuple((4*v+a,4*v+b,0,0) for a,b in pair);key,loops=T.glue(key,selfedges);dst=table.setdefault(key,{})
            for (a,b,c,d),coeff in B.quotient(G.factor_loops(loops).d).items():m=(a+exponent,b,c,d);dst[m]=dst.get(m,0)+coeff;addwork(1)
        observe(table);tables[v]=clean(table);regions[v]={v}
    for node,left,right in steps:
        a,b=regions[left],regions[right];connections=[e for e in edges if (e[0]//4 in a and e[1]//4 in b) or (e[0]//4 in b and e[1]//4 in a)];table={}
        for ka,pa in tables[left].items():
            for kb,pb in tables[right].items():
                key,loops=T.glue(ka+kb,connections);poly=mult(pa,pb)
                if loops:poly=mult(poly,B.quotient(G.factor_loops(loops).d))
                dst=table.setdefault(key,{})
                addwork(len(poly))
                for m,c in poly.items():dst[m]=dst.get(m,0)+c
                observe(table)
        tables[node]=clean(table);regions[node]=a|b
        del tables[left],tables[right],regions[left],regions[right]
    table=tables[root] if root is not None else {():{(0,0,0,0):1}};assert set(table)<={()}
    out=mult(mult(table.get((),{}),B.quotient(U.decode(spec['factor']))),B.quotient(G.factor_loops(spec['loops']).d))
    return out,{'scalar_updates_including_accumulation':updates,'peak_live_monomial_slots':peak,'method':method}
