"""Stream Gram rows; never allocate the full outer-by-inner pairing matrix."""
from capped_action import C,A
from math import comb

def projection(basis,inners,count):
    outer=sorted(set().union(*(set(v) for v in basis)));inner=sorted(set().union(*(set(v) for v in inners.values())))
    arrays={k:C.arc_arrays(k,count) for k in set(outer+inner)}
    outputs={side:[{} for _ in basis] for side in inners}
    for row_index,o in enumerate(outer):
        signatures=[C.loop_signature(arrays[o],arrays[i]) for i in inner]
        for side,values in inners.items():
            groups={}
            for i,sig in zip(inner,signatures):
                if i in values:A.accumulate(groups.setdefault(sig,{}),values[i])
            value={}
            for (n,a,b),p in groups.items():
                delta={(2*n-4*k,a,0,b):(-1)**n*comb(n,k) for k in range(n+1)}
                A.accumulate(value,A.product(p,delta))
            for j,base in enumerate(basis):
                if o in base:A.accumulate(outputs[side][j],A.product(base[o],value))
        if row_index%100==0:print('Gram row',row_index,'/',len(outer),'inner states',len(inner),flush=True)
    return {s:[{m:c for m,c in p.items() if c} for p in states] for s,states in outputs.items()}, {'gram_rows':len(outer),'gram_columns':len(inner),'gram_pairs':len(outer)*len(inner),'row_streamed':True}
