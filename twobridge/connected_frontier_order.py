"""Planar-frontier order search retaining a connected unprocessed region.

Only the evaluation order changes; all diagram edges and local tensors stay
unchanged. Orders and their exact cut counts are immutable inputs to replay.
"""
from collections import Counter


def order(edges,beam_width=200):
    n=len(edges)//4;adj=[Counter(edges[v,j][0][0] for j in range(4)) for v in range(n)]
    neigh=[sum(1<<u for u in a if u!=v) for v,a in enumerate(adj)]
    full=(1<<n)-1
    def connected(mask):
        if not mask:return True
        seen=mask&-mask;todo=seen
        while todo:
            low=todo&-todo;todo-=low
            new=neigh[low.bit_length()-1]&mask&~seen
            todo|=new;seen|=new
        return seen==mask
    beam={0:(0,0,0,(),full)}
    for step in range(n):
        candidates={}
        for mask,(peak,area,cut,path,front) in beam.items():
            options=front
            while options:
                low=options&-options;options-=low;v=low.bit_length()-1
                back=sum(count for u,count in adj[v].items() if mask>>u&1)
                newcut=cut+4-2*back-adj[v].get(v,0)
                newmask=mask|low;score=(max(peak,newcut),area+newcut,newcut)
                old=candidates.get(newmask)
                if old is not None and old[:3]<=score:continue
                candidates[newmask]=(*score,path+(v,),(front|neigh[v])&~newmask)
        beam={}
        for mask in sorted(candidates,key=lambda m:candidates[m][:3]):
            if connected(full^mask):beam[mask]=candidates[mask]
            if len(beam)>=beam_width:break
        if not beam:raise ValueError('no connected-complement order; graph may have articulations')
        if step%20==0:print('connected order step',step,'best',min(v[:3] for v in beam.values()),flush=True)
    best=min(beam.values());print('connected order peak',best[0],'area',best[1],flush=True)
    return list(best[3])

if __name__=='__main__':
    from le_geometry import peripheral,as_curve
    from skein_store import Store,digest
    from trefoil_pipeline import DEFAULT_DB
    from exact_relative_frontier import compile_exact,contract_exact
    import graph_bracket as G
    store=Store(DEFAULT_DB);spec=compile_exact([as_curve(peripheral(13,5,0)[0])],store)
    edges=G.decode(tuple(tuple(row) for row in spec['edges']))
    new=dict(spec,order=order(edges));store.put(digest(new),'compiled',0,new)
    print('NEW ORDER TASK',digest(new),flush=True)
    result,task,reused=contract_exact(new,store,max_terms=25000000)
    print('RESULT',task,'terms',len(result),flush=True)
