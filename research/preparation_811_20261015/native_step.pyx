# cython: language_level=3
from graph_bracket import add, neg
def step_match(key,v,pair,edges,done):
    conn={}
    for a,b,u,w in key:conn[a]=(b,(u,w));conn[b]=(a,(-u,-w))
    for j in range(4):
        h=4*v+j;(u,k),w=edges[v,j];d=4*u+k
        if u not in done:
            conn[h]=(d,w);conn[d]=(h,neg(w))
    loops=[]
    for i,j in pair:
        a,b=4*v+i,4*v+j;aa,wa=conn[a];bb,wb=conn[b]
        del conn[a];del conn[b]
        if aa==b:loops.append(wa)
        else:
            w=add(neg(wa),wb);conn[aa]=(bb,w);conn[bb]=(aa,neg(w))
    return tuple((a,b,*w) for a,(b,w) in sorted(conn.items()) if a<b),loops
