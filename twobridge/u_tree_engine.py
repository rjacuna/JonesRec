"""Exact branching contraction of the winding-labelled U diagram.

Leaves resolve one crossing; internal nodes glue disjoint regions. Boundary
ports and signed winding are retained verbatim. This backend does not impose
extra skein relations or assume a longitude/meridian linearity property.
"""
import time
from u_laurent_engine import PAIRS, encode, decode, multiply, edges_of
import graph_bracket as G
from skein_store import digest
from certification_progress import report

VERSION = 'u-tree-v0.4.0'


def polynomial_product(a,b):
    # Small sparse products avoid parent conversion; large ones use Singular.
    if len(a)*len(b)<1024:return multiply(a,b)
    from sage.all import PolynomialRing,QQ
    ring=PolynomialRing(QQ,names=('a','x','xp','y'))
    def positive(poly):
        shift=min(m[0] for m in poly) if poly else 0
        return ring({(e-shift,x,xp,y):c for (e,x,xp,y),c in poly.items()}),shift
    aa,sa=positive(a);bb,sb=positive(b)
    return {(e+sa+sb,x,xp,y):int(c) for (e,x,xp,y),c in (aa*bb).dict().items()}



def glue(key, connections):
    conn = {}
    for a, b, u, v in key:
        conn[a] = (b, (u, v)); conn[b] = (a, (-u, -v))
    loops = []
    for a, b, w in connections:
        aa, wa = conn[a]; bb, wb = conn[b]
        del conn[a]; del conn[b]
        if aa == b:
            loops.append(G.add(wa, G.neg(w)))
        else:
            total = G.add(G.add(G.neg(wa), w), wb)
            conn[aa] = (bb, total); conn[bb] = (aa, G.neg(total))
    return tuple((a,b,*w) for a,(b,w) in sorted(conn.items()) if a < b), loops


def diagram_edges(spec):
    return [(4*v+h, 4*u+j, (x,y)) for v,h,u,j,x,y in spec['edges'] if 4*v+h < 4*u+j]


def plan(spec, method='greedy'):
    """A binary contraction certificate: leaf vertices, then disjoint unions."""
    n = len(spec['order']); edges = diagram_edges(spec)
    steps = []; regions = {v: frozenset([v]) for v in range(n)}
    def cut(region):
        return sum((a//4 in region) != (b//4 in region) for a,b,w in edges)
    cuts = {v: cut(r) for v,r in regions.items()}
    next_id = n
    if method == 'sweep':
        ids = list(spec['order'])
        if not ids: return [], None
        current = ids[0]
        for other in ids[1:]:
            steps.append((next_id,current,other)); current = next_id; next_id += 1
        return steps, current
    if method in ('window','window12'):
        order=list(spec['order']);graph=edges_of(spec);counts=[1];keys={()};done=set()
        for v in order:
            keys={G.step_match(k,v,pair,graph,done)[0] for k in keys for exp,pair in PAIRS}
            if len(keys)>100000:raise RuntimeError('window topology guard')
            counts.append(len(keys));done.add(v)
        # DP chooses exact graph regions, using coefficient-free topology as
        # an upper bound; no coefficient specialization or pruning occurs.
        local={};dp={0:(2,0,[])}
        for stop in range(1,n+1):
            candidates=[]
            for start in range(max(0,stop-(12 if method=='window12' else 8)),stop):
                region=set();keys={()};peak=1
                for v in order[start:stop]:
                    leaf={glue(tuple((4*v+a,4*v+b,0,0) for a,b in pair),[e for e in edges if e[0]//4==v and e[1]//4==v])[0] for exp,pair in PAIRS}
                    connections=[e for e in edges if (e[0]//4 in region and e[1]//4==v) or (e[1]//4 in region and e[0]//4==v)]
                    keys={glue(a+b,connections)[0] for a in keys for b in leaf}
                    peak=max(peak,len(keys));region.add(v)
                    if peak>4096:break
                if peak>4096 or counts[start]*len(keys)>2000000:continue
                previous,work,blocks=dp[start]
                candidates.append((max(previous,counts[stop],peak),work+counts[start]*len(keys),blocks+[(start,stop)]))
            dp[stop]=min(candidates)
        cursor=n;current=None
        for start,stop in dp[n][2]:
            block=order[start]
            for other in order[start+1:stop]:
                steps.append((cursor,block,other));block=cursor;cursor+=1
            if current is None:current=block
            else:steps.append((cursor,current,block));current=cursor;cursor+=1
        return steps,current
    if method in ('block4','block8'):
        size=int(method[5:]); roots=[]; cursor=n
        order=list(spec['order'])
        for start in range(0,len(order),size):
            current=order[start]
            for other in order[start+1:start+size]:
                steps.append((cursor,current,other));current=cursor;cursor+=1
            roots.append(current)
        if not roots:return [],None
        current=roots[0]
        for other in roots[1:]:
            steps.append((cursor,current,other));current=cursor;cursor+=1
        return steps,current
    if method not in ('greedy','balanced','product','state','statecost'):
        raise ValueError('unknown tree planner')
    topology = {}
    trial_cache = {}
    if method in ('state','statecost'):
        for v in regions:
            connections=[e for e in edges if e[0]//4==v and e[1]//4==v]
            topology[v]={glue(tuple((4*v+a,4*v+b,0,0) for a,b in pair),connections)[0] for exponent,pair in PAIRS}
    while len(regions) > 1:
        candidates = []
        ids = sorted(regions)
        for ii,a in enumerate(ids):
            for b in ids[ii+1:]:
                union = regions[a] | regions[b]; out = cut(union)
                if out == cuts[a]+cuts[b] and any(cuts.values()): continue
                # Rank the actual open interface, not vertex/crossing count.
                score = ((out, cuts[a]+cuts[b], len(union)) if method == 'greedy'
                         else (max(out,cuts[a],cuts[b]), cuts[a]+cuts[b],out,len(union)))
                if method == 'product': score=(cuts[a]+cuts[b],out,len(union))
                if method in ('state','statecost'):
                    product=len(topology[a])*len(topology[b])
                    if product>50000 and len(union)!=n: continue
                    if (a,b) not in trial_cache:
                        connections=[e for e in edges if (e[0]//4 in regions[a] and e[1]//4 in regions[b]) or (e[0]//4 in regions[b] and e[1]//4 in regions[a])]
                        trial_cache[a,b]=({()} if len(union)==n else {glue(ka+kb,connections)[0] for ka in topology[a] for kb in topology[b]})
                    reachable=len(trial_cache[a,b])
                    score=((reachable,product,out,len(union)) if method=='state' else (product+8*reachable,reachable,out,len(union)))
                candidates.append((score,a,b,union,out))
        if not candidates and method in ('state','statecost') and any(cuts.values()):
            raise RuntimeError('state planner pair guard')
        if not candidates:  # disconnected closed components
            a,b = ids[:2]; union=regions[a]|regions[b]; out=cut(union)
        else:
            _,a,b,union,out = min(candidates)
        if method in ('state','statecost'):
            if (a,b) in trial_cache: topology[next_id]=trial_cache[a,b]
            else: topology[next_id]={()}
            del topology[a];del topology[b]
            trial_cache={key:value for key,value in trial_cache.items() if a not in key and b not in key}
        steps.append((next_id,a,b)); del regions[a]; del regions[b]
        del cuts[a]; del cuts[b]; regions[next_id]=union; cuts[next_id]=out; next_id+=1
    return steps, next(iter(regions),None)


def _save(store, task, node, table, chunk_size):
    """Bounded immutable chunks, with completion manifest written last."""
    if store is None: return
    items = sorted(table.items()); hashes=[]
    for offset in range(0,len(items),chunk_size):
        chunk=[[key,encode(poly)] for key,poly in items[offset:offset+chunk_size]]
        slot=str(node)+':'+str(offset//chunk_size)
        hashes.append(store.put(task,'tree_chunk',slot,chunk))
    store.put(task,'tree_node',node,{'chunks':hashes,'states':len(table),
                                   'terms':sum(map(len,table.values()))})


def _load(store,task,node):
    if store is None: return None
    manifest=store.get(task,'tree_node',node)
    if manifest is None: return None
    result={}
    for index,expected in enumerate(manifest['chunks']):
        chunk=store.get(task,'tree_chunk',str(node)+':'+str(index))
        if chunk is None or digest(chunk)!=expected: raise ValueError('invalid tree chunk')
        result.update({tuple(tuple(e) for e in key):decode(poly) for key,poly in chunk})
    if len(result)!=manifest['states']: raise ValueError('invalid state count')
    return result


def evaluate(spec, store=None, task=None, method='greedy', max_states=100000,
             max_pairs=10000000, chunk_size=1000, progress=False):
    if store is not None and task is None: raise ValueError('task identity required')
    steps,root=plan(spec,method); n=len(spec['order']); edges=diagram_edges(spec)
    design={'version':VERSION,'diagram':digest(spec),'method':method,'steps':steps}
    if store: store.put(task,'tree_input',0,design)
    tables={};regions={};started=time.monotonic();peak=0;pairs=0;max_product=0;peak_terms=0;resumed=0;peak_live_states=0;peak_live_terms=0
    def accept(node,table,region):
        nonlocal peak,peak_terms,peak_live_states,peak_live_terms
        tables[node]=table;regions[node]=region;peak=max(peak,len(table))
        peak_terms=max(peak_terms,sum(map(len,table.values())))
        peak_live_states=max(peak_live_states,sum(len(t) for t in tables.values()))
        peak_live_terms=max(peak_live_terms,sum(sum(map(len,t.values())) for t in tables.values()))
        if max_states is not None and len(table)>max_states:
            _save(store,task,node,table,chunk_size)
            raise RuntimeError('tree state guard; completed node saved')
    for v in range(n):
        table=_load(store,task,v)
        if table is None:
            table={}; self_edges=[e for e in edges if e[0]//4==v and e[1]//4==v]
            for exponent,pair in PAIRS:
                key=tuple((4*v+a,4*v+b,0,0) for a,b in pair)
                key,loops=glue(key,self_edges);poly=G.factor_loops(loops).d
                dst=table.setdefault(key,{})
                for (e,a,b,c),value in poly.items(): dst[e+exponent,a,b,c]=dst.get((e+exponent,a,b,c),0)+value
            table={k:{m:c for m,c in p.items() if c} for k,p in table.items() if any(p.values())}
            _save(store,task,v,table,chunk_size)
        else: resumed+=1
        accept(v,table,frozenset([v]))
    for index,(node,left,right) in enumerate(steps):
        a,b=regions[left],regions[right];region=a|b
        table=_load(store,task,node)
        if table is None:
            product=len(tables[left])*len(tables[right]);max_product=max(max_product,product)
            if max_pairs is not None and product>max_pairs:
                raise RuntimeError('tree pair guard; child nodes retained')
            connections=[e for e in edges if (e[0]//4 in a and e[1]//4 in b) or (e[0]//4 in b and e[1]//4 in a)]
            table={}
            for ka,pa in tables[left].items():
                for kb,pb in tables[right].items():
                    key,loops=glue(ka+kb,connections)
                    factor=G.factor_loops(loops).d
                    poly=polynomial_product(pa,pb)
                    if loops: poly=multiply(poly,factor)
                    dst=table.setdefault(key,{})
                    for m,c in poly.items():dst[m]=dst.get(m,0)+c
            pairs+=product
            table={k:{m:c for m,c in p.items() if c} for k,p in table.items() if any(p.values())}
            _save(store,task,node,table,chunk_size)
        else:resumed+=1
        accept(node,table,region)
        del tables[left];del tables[right];del regions[left];del regions[right]
        report('tree_node_completed',task=task,node=node,completed=index+1,total=len(steps),states=len(table))
        if progress:print('TREE',method,index+1,'/',len(steps),'states',len(table),flush=True)
    table=tables[root] if root is not None else {():{(0,0,0,0):1}}
    if set(table)-{()}:raise ValueError('unclosed tree boundary')
    answer=multiply(table.get((),{}),decode(spec['factor']))
    answer=multiply(answer,G.factor_loops(spec['loops']).d)
    stats={'version':VERSION,'method':method,'peak_states':peak,'peak_terms_per_table':peak_terms,
           'peak_live_states':peak_live_states,'peak_live_terms':peak_live_terms,
           'pair_products':pairs,'maximum_pair_product':max_product,'nodes_reused':resumed,
           'seconds':time.monotonic()-started,'final_terms':len(answer)}
    if store:store.put(task,'tree_result',0,{'polynomial':encode(answer)})
    return answer,stats
