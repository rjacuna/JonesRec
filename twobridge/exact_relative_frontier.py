"""Resumable integer polynomial relative-TL contraction.

This is the same state sum as fusion_tangle.contract, computed exactly in
ZZ[t,x,y] with x'=x. Multiplying each layer by t^5 keeps all t exponents
nonnegative (a smoothing closes at most two trivial loops). Final t^(-5c)
restores the bracket. It avoids thousands of separate interpolation points.
"""
import base64
import hashlib
import json
import resource
import sys
import time
import zlib
from sage.all import QQ,ZZ,PolynomialRing
import graph_bracket as G
from skein_store import digest,canonical


def compile_exact(curves,store,r3_iterations=20000):
    e,loops=G.from_curves(curves)
    input_record={'edges':[list(row) for row in G.canonical(e)],'loops':[list(w) for w in loops],
                  'r3_iterations':r3_iterations,'schema':'exact-relative-frontier-input-v1'}
    task=digest(input_record);store.put(task,'input',0,input_record)
    old=store.get(task,'compiled',0)
    if old:return old
    original=len(e)//4;e,f,counts=G.simplify(e)
    if r3_iterations:
        e,g=G.level_simplify(e,iterations=r3_iterations,verbose=True);f=f*g
    spec={'schema':'exact-relative-frontier-v1','edges':[list(row) for row in G.canonical(e)],
          'loops':[list(w) for w in loops],'factor':[[*m,int(c)] for m,c in sorted(f.d.items())],
          'original_crossings':original}
    store.put(task,'reduced_graph',0,spec)
    e=G.decode(tuple(tuple(row) for row in spec['edges']))
    spec['order']=G.crossing_order(e,beam_width=200,verbose=True)
    store.put(task,'compiled',0,spec)
    print('compiled exact',original,'->',len(spec['order']),flush=True)
    return spec


def contract_exact(spec,store,max_terms=2000000,max_memory_gib=18,coefficient_ring=QQ):
    # QQ's native coefficient storage is faster on small integers. Every
    # operation still has integer coefficients; final ZZ coercion rejects
    # fractions. Both backends use exactly the same immutable checkpoints.
    if coefficient_ring not in (QQ,ZZ):raise ValueError('exact characteristic-zero backend required')
    task=digest(spec);old=store.get(task,'result',0)
    if old is not None:return old,task,True
    R=PolynomialRing(coefficient_ring,names=('t','x','y'));t,x,y=R.gens()
    e=G.decode(tuple(tuple(row) for row in spec['edges']));order=spec['order']
    states={():R(1)};start=0;started=time.time()
    raw_slots=list(map(int,store.slots(task,'exact_frontier')))
    shard_slots=list(map(int,store.slots(task,'exact_frontier_sharded')))
    if raw_slots or shard_slots:
        start=max(raw_slots+shard_slots);states={}
        if start in shard_slots:
            manifest=store.get(task,'exact_frontier_sharded',start)
            for ref in manifest['chunks']:
                block=store.get(task,'exact_frontier_chunk',ref)
                content=zlib.decompress(base64.b64decode(block['zlib_base64']))
                assert hashlib.sha256(content).hexdigest()==block['uncompressed_sha256']
                for key,poly in json.loads(content):
                    states[tuple(tuple(row) for row in key)]=R({tuple(row[:3]):ZZ(row[3]) for row in poly})
            assert len(states)==manifest['state_count']
        else:
            snap=store.get(task,'exact_frontier',start)
            states={tuple(tuple(row) for row in key):R({tuple(row[:3]):ZZ(row[3]) for row in poly}) for key,poly in snap['states']}
            del snap
    def checkpoint(layer):
        # Persist bounded chunks before publishing the complete manifest.
        # Old raw frontiers remain intact and readable.
        keys=sorted(states);chunks=[]
        for offset in range(0,len(keys),8192):
            group=keys[offset:offset+8192]
            rows=[[key,[[*m,str(c)] for m,c in sorted(states[key].dict().items())]] for key in group]
            content=canonical(rows).encode();del rows
            block={'schema':'zlib-json-frontier-chunk-v1',
                   'uncompressed_sha256':hashlib.sha256(content).hexdigest(),
                   'zlib_base64':base64.b64encode(zlib.compress(content)).decode()}
            slot=f'{layer}:{offset//8192}'
            store.put(task,'exact_frontier_chunk',slot,block);chunks.append(slot)
        store.put(task,'exact_frontier_sharded',layer,
                  {'schema':'exact-frontier-manifest-v1','layer':layer,
                   'state_count':len(states),'chunks':chunks})
    if start and start not in shard_slots:
        checkpoint(start)
        print('converted saved frontier to compressed chunks',start,flush=True)
    done=set(order[:start]);loop_factors={}
    for idx in range(start,len(order)):
        v=order[idx];new={}
        # Release processed input states; the complete input checkpoint is immutable.
        # Exact integer addition makes the result independent of visitation order.
        while states:
            key,p=states.popitem()
            for exponent,pairs in [(-1,[(0,1),(2,3)]),(1,[(0,3),(1,2)])]:
                kk,loops=G.step_match(key,v,pairs,e,done)
                sig=(exponent,tuple(sorted((abs(a),abs(b)) for a,b in loops)))
                if sig not in loop_factors:
                    trivial=sum(w==(0,0) for w in sig[1]);assert trivial<=2
                    factor=t**(5+exponent-2*trivial)*(-1-t**4)**trivial
                    for w in sig[1]:
                        assert w in ((0,0),(1,0),(0,1),(1,1)),w
                        if w in ((1,0),(0,1)):factor*=x
                        elif w==(1,1):factor*=y
                    loop_factors[sig]=factor
                new[kk]=new.get(kk,R(0))+p*loop_factors[sig]
        states={key:p for key,p in new.items() if p};done.add(v)
        terms=sum(p.number_of_terms() for p in states.values())
        rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        if sys.platform!='darwin':rss*=1024
        memory_stop=max_memory_gib is not None and rss>max_memory_gib*2**30
        if (idx+1)%10==0 or idx+1==len(order) or terms>max_terms or memory_stop:
            checkpoint(idx+1)
            print('exact frontier',idx+1,'/',len(order),'states',len(states),'terms',terms,'seconds',round(time.time()-started,2),flush=True)
        if memory_stop:raise InterruptedError('durable frontier exceeds configured host memory budget')
        if terms>max_terms:raise InterruptedError('durable frontier exceeds configured term budget')
    assert set(states)=={()}
    # Convert back to the established integer Laurent-polynomial encoding.
    out=G.Poly({(int(m[0])-5*len(order),int(m[1]),0,int(m[2])):int(ZZ(c)) for m,c in states[()].dict().items()})
    f=G.Poly({tuple(row[:-1]):row[-1] for row in spec['factor']})
    out=out*f*G.factor_loops(spec['loops'])
    merged={}
    for (a,b,c,d),coefficient in out.d.items():merged[a,b+c,d]=merged.get((a,b+c,d),0)+coefficient
    result=[[*m,c] for m,c in sorted(merged.items()) if c]
    store.put(task,'result',0,result)
    return result,task,False

if __name__=='__main__':
    from le_geometry import peripheral,as_curve
    from skein_store import Store
    from trefoil_pipeline import DEFAULT_DB
    store=Store(DEFAULT_DB)
    spec=compile_exact([as_curve(peripheral(13,5,0)[0])],store)
    result,task,reused=contract_exact(spec,store)
    print('RESULT',task,'terms',len(result),flush=True)
