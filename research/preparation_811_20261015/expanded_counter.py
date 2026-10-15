"""Count the original scalar engine's work using exact packed frontiers.

This is a counter verifier, not the production evaluator. It avoids expanding
A coefficients just to count their nonzero slots. Balanced digit detection is
an exact integer operation, not sampling or a support estimate.
"""
from functools import lru_cache
import packed_polynomial_burden as K

@lru_cache(maxsize=8192)
def masks(bits,n):
    lane=((1<<(bits*n))-1)//((1<<bits)-1)
    return lane,lane<<(bits-1)


def nonzeros(value,bits):
    if not value:return 0
    n=(abs(value).bit_length()+bits-1)//bits+1
    lane,bias=masks(bits,n);p=(value+bias)^bias
    shift=1
    while shift<bits:p|=p>>shift;shift*=2
    return (p&lane).bit_count()


def count(spec):
    states={():{(0,0):(0,1,32,1)}};done=set();edges=K.B.U.edges_of(spec)
    trace=[];original=K.B.G.step_match
    for v in spec['order']:
        sizes={};cache={}
        for key,p in states.items():
            frozen=tuple(sorted((q,z[:3]) for q,z in p.items()))
            if frozen not in cache:cache[frozen]=sum(nonzeros(z[1],z[2]) for z in p.values())
            sizes[key]=cache[frozen]
        expanded=[0]
        def measured(key,vertex,pair,e,d):
            target,loops=original(key,vertex,pair,e,d)
            expanded[0]+=sizes[key]*len(K.B.quotient(K.B.G.factor_loops(loops).d))
            return target,loops
        K.B.G.step_match=measured
        try:states,row=K.step(states,v,edges,done)
        finally:K.B.G.step_match=original
        done.add(v);trace.append(dict(row,native_scalar_updates=expanded[0]))
    out=K.unpack(states.get((),{}));final=0
    for factor in [K.B.quotient(K.B.U.decode(spec['factor'])),K.B.quotient(K.B.G.factor_loops(spec['loops']).d)]:
        final+=len(out)*len(factor);out=K.B.U.multiply(out,factor)
    return out,{'native_scalar_updates':sum(r['native_scalar_updates'] for r in trace)+final,
        'packed_updates':sum(r['packed_updates'] for r in trace),
        'template_updates':sum(r['template_updates'] for r in trace),'final_scalar_updates':final}
