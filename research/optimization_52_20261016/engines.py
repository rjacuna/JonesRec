"""Five isolated exact-computation experiments; no production patches."""
import copy
from functools import lru_cache
import packed_polynomial_burden as K
import structural_burden as B
from compact import make_plan,transition


def freeze(p):return tuple(sorted((key,value[:3]) for key,value in p.items()))


def finish(poly,spec):
    out=K.unpack(poly)
    for factor in [B.quotient(B.U.decode(spec['factor'])),B.quotient(B.G.factor_loops(spec['loops']).d)]:
        out=B.U.multiply(out,factor)
    return out


def compile_plans(spec):
    edges=B.U.edges_of(spec);done=set();plans=[]
    for v in spec['order']:plans.append(make_plan(edges,done,v));done.add(v)
    return tuple(plans)


def compact_audit(spec,plans,pool_output=False):
    states={b'':0};pool=[{(0,0):(0,1,32,1)}];work=prep=0;max_states=1;max_pool=1
    for plan in plans:
        groups={};factors={}
        for code,ident in sorted(states.items()):
            for which,exponent in enumerate((-1,1)):
                target,loops=transition(code,plan,which)
                if loops not in factors:factors[loops]=B.quotient(B.G.factor_loops(loops).d)
                for (a,b,c,d),coefficient in factors[loops].items():
                    label=target,ident,(a+exponent,b,c,d)
                    groups[label]=groups.get(label,0)+coefficient;prep+=1
        new={}
        for (target,ident,shift),c in groups.items():
            if c:work+=K.add_shift(new.setdefault(target,{}),pool[ident],shift,c)
        states={};ids={};newpool=[]
        for key,p in new.items():
            if not p:continue
            f=freeze(p)
            if f not in ids:ids[f]=len(newpool);newpool.append(p)
            states[key]=ids[f]
        pool=newpool;max_states=max(max_states,len(states));max_pool=max(max_pool,len(pool))
    if set(states)-{b''}:raise ValueError('open compact frontier')
    return finish(pool[states[b'']] if states else {},spec),{'packed_updates':work,'template_updates':prep,
           'max_states':max_states,'max_polynomials':max_pool}


def monomial_step(states,v,edges,done):
    ids={};pool=[];groups={};factors={};prep=0
    for key,p in sorted(states.items()):
        rows=tuple(sorted(p.items()))
        if len(rows)==1:
            (xx,yy),(aa,z,bits,bound)=rows[0]
            f=(((0,0),(0,z,bits)),)
        else:
            aa=min(row[0] for m,row in rows);xx=rows[0][0][0];yy=min(m[1] for m,row in rows)
            f=tuple(((x-xx,y-yy),(a-aa,z,bits)) for (x,y),(a,z,bits,bound) in rows)
        if f not in ids:
            ids[f]=len(pool)
            pool.append({(x-xx,y-yy):(a-aa,z,bits,bound) for (x,y),(a,z,bits,bound) in rows})
        ident=ids[f]
        for exponent,pair in B.PAIRS:
            target,loops=B.G.step_match(key,v,pair,edges,done);loops=tuple(loops)
            if loops not in factors:factors[loops]=B.quotient(B.G.factor_loops(loops).d)
            for (a,b,c,d),coefficient in factors[loops].items():
                label=target,ident,(a+exponent+aa,b+xx,c,d+yy)
                groups[label]=groups.get(label,0)+coefficient;prep+=1
    new={};work=0
    for (target,ident,shift),c in groups.items():
        if c:work+=K.add_shift(new.setdefault(target,{}),pool[ident],shift,c)
    return {k:p for k,p in new.items() if p},{'packed_updates':work,'template_updates':prep}


def batched_step(states,v,edges,done,buckets=4):
    ids={};pool=[];items=[]
    for key,p in sorted(states.items()):
        f=freeze(p)
        if f not in ids:ids[f]=len(pool);pool.append(p)
        items.append((key,ids[f]))
    del ids
    new={};work=prep=0;max_groups=0
    for bucket in range(buckets):
        groups={};factors={}
        for key,ident in items:
            for exponent,pair in B.PAIRS:
                target,loops=B.G.step_match(key,v,pair,edges,done)
                if hash(target)%buckets!=bucket:continue
                loops=tuple(loops)
                if loops not in factors:factors[loops]=B.quotient(B.G.factor_loops(loops).d)
                for (a,b,c,d),coefficient in factors[loops].items():
                    label=target,ident,(a+exponent,b,c,d)
                    groups[label]=groups.get(label,0)+coefficient;prep+=1
        max_groups=max(max_groups,len(groups))
        for (target,ident,shift),c in groups.items():
            if c:work+=K.add_shift(new.setdefault(target,{}),pool[ident],shift,c)
    return {k:p for k,p in new.items() if p},{'packed_updates':work,'template_updates':prep,'max_groups':max_groups}


def step_audit(spec,step):
    states={():{(0,0):(0,1,32,1)}};done=set();edges=B.U.edges_of(spec);work=prep=0
    for v in spec['order']:
        states,row=step(states,v,edges,done);done.add(v);work+=row['packed_updates'];prep+=row['template_updates']
    if set(states)-{()}:raise ValueError('open frontier')
    return finish(states.get((),{}),spec),{'packed_updates':work,'template_updates':prep}


def slice_plans(spec):
    # Resolve one crossing at the first largest cut, preserving both branches.
    if not spec['order']:return (spec,)
    cuts=B.profile(spec)['cuts'];v=spec['order'][cuts.index(max(cuts))]
    result=[]
    for exponent,pair in B.PAIRS:
        edges,loops=B.G.reconnect(B.U.edges_of(spec),{v},[tuple((v,j) for j in ij) for ij in pair])
        edges,extra,_=B.G.simplify(edges);edges=B.normalize(edges)
        factor=B.G.Poly(B.U.decode(spec['factor']))*B.G.Poly.const(1,exponent)*B.G.factor_loops(loops)*extra
        plan=copy.deepcopy(spec);plan.update(edges=B.encoded(edges),factor=B.U.encode(factor.d),
              order=B.G.crossing_order(edges,beam_width=50),contracted_crossings=len(edges)//4)
        result.append(plan)
    return tuple(result)


def sliced_audit(spec,plans):
    out={};work=prep=0
    for plan in plans:
        p,stats=K.audit(plan)
        for m,c in p.items():out[m]=out.get(m,0)+c
        work+=stats['packed_updates'];prep+=stats['template_updates']
    return {m:c for m,c in out.items() if c},{'packed_updates':work,'template_updates':prep,'branches':len(plans)}


@lru_cache(maxsize=100000)
def open_operator(plans,start):
    """One row of an exact open-boundary tangle map, before closure."""
    states={start:{(0,0,0,0):1}}
    for plan in plans:
        new={};factors={}
        for code,p in states.items():
            for which,exponent in enumerate((-1,1)):
                target,loops=transition(code,plan,which)
                if loops not in factors:factors[loops]=B.quotient(B.G.factor_loops(loops).d)
                factor={(a+exponent,b,c,d):n for (a,b,c,d),n in factors[loops].items()}
                product=B.U.multiply(p,factor);dst=new.setdefault(target,{})
                for m,c in product.items():dst[m]=dst.get(m,0)+c
        states={k:{m:c for m,c in p.items() if c} for k,p in new.items() if any(p.values())}
    return tuple((key,tuple(sorted(p.items()))) for key,p in sorted(states.items()))


def tangle_audit(spec,plans,blocksize=2):
    states={b'':{(0,0):(0,1,32,1)}};work=prep=0
    for offset in range(0,len(plans),blocksize):
        block=plans[offset:offset+blocksize];pool=[];ids={};groups={}
        for code,p in sorted(states.items()):
            f=freeze(p)
            if f not in ids:ids[f]=len(pool);pool.append(p)
            ident=ids[f]
            for target,terms in open_operator(block,code):
                for shift,c in terms:
                    label=target,ident,shift;groups[label]=groups.get(label,0)+c;prep+=1
        new={}
        for (target,ident,shift),c in groups.items():
            if c:work+=K.add_shift(new.setdefault(target,{}),pool[ident],shift,c)
        states={k:p for k,p in new.items() if p}
    if set(states)-{b''}:raise ValueError('open tangle frontier')
    return finish(states.get(b'',{}),spec),{'packed_updates':work,'template_updates':prep}
