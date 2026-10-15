"""Exact heap implementation of existing cut-based binary tree heuristics."""
import heapq
import u_tree_engine as T

def plan(spec,method='greedy'):
    assert method in ['greedy','balanced','product']
    n=len(spec['order']);adj={i:{} for i in range(n)};sizes={i:1 for i in range(n)};cuts={i:0 for i in range(n)};active=set(range(n));heap=[];steps=[]
    for a,b,w in T.diagram_edges(spec):
        a//=4;b//=4
        if a==b:continue
        adj[a][b]=adj[a].get(b,0)+1;adj[b][a]=adj[b].get(a,0)+1;cuts[a]+=1;cuts[b]+=1
    def push(a,b):
        if a>b:a,b=b,a
        out=cuts[a]+cuts[b]-2*adj[a][b];size=sizes[a]+sizes[b]
        if method=='greedy':score=(out,cuts[a]+cuts[b],size)
        elif method=='product':score=(cuts[a]+cuts[b],out,size)
        else:score=(max(out,cuts[a],cuts[b]),cuts[a]+cuts[b],out,size)
        heapq.heappush(heap,(score,a,b))
    for a in active:
        for b in adj[a]:
            if a<b:push(a,b)
    cursor=n
    while len(active)>1:
        while heap and (heap[0][1] not in active or heap[0][2] not in active):heapq.heappop(heap)
        if heap:_,a,b=heapq.heappop(heap)
        else:
            assert not any(cuts[x] for x in active)
            ids=sorted(active);_,a,b=min((sizes[a]+sizes[b],a,b) for i,a in enumerate(ids) for b in ids[i+1:])
        links={}
        for old in [a,b]:
            for x,count in adj[old].items():
                if x not in [a,b]:links[x]=links.get(x,0)+count
        sizes[cursor]=sizes[a]+sizes[b];cuts[cursor]=cuts[a]+cuts[b]-2*adj[a].get(b,0);adj[cursor]=links
        active.remove(a);active.remove(b);active.add(cursor)
        for x,count in links.items():
            adj[x].pop(a,None);adj[x].pop(b,None);adj[x][cursor]=count;push(x,cursor)
        del adj[a],adj[b];steps.append((cursor,a,b));cursor+=1
    return steps,next(iter(active),None)
