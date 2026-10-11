"""Formal relative colored braiding: fusion kernels, shared TL frontier.

Only local colored morphisms are lowered to matchings. No cable crossing
diagram, probe colors, meridian samples, or scalar closure is used. Essential
loops remain formal x,xprime,y. This hybrid does not keep a global fusion tree.
"""
from functools import lru_cache
from collections import defaultdict
from sage.all import PolynomialRing
import graph_bracket as G
from skein2disk import Poly,seg_intersection
from fusion_tangle import KL

R,A=KL.R,KL.A
P=PolynomialRing(R,names=('x','xp','y'))
xx,xp,yy=P.gens()
delta=-A**2-A**-2


@lru_cache(None)
def compose_matching(n,m,p,left,right):
    """left:m->p after right:n->m; natural order on input/output ports."""
    neighbors=defaultdict(list)
    def install(matching,mapping):
        for i,j in enumerate(matching):
            if i<j:
                a,b=mapping(i),mapping(j)
                neighbors[a].append(b); neighbors[b].append(a)
    install(right,lambda i:('in',i) if i<n else ('mid',i-n))
    install(left,lambda i:('mid',i) if i<m else ('out',i-m))
    boundary=[('in',i) for i in range(n)]+[('out',i) for i in range(p)]
    indices={v:i for i,v in enumerate(boundary)}; seen=set(); result=[None]*(n+p); loops=0
    for start in boundary:
        if start in seen:
            continue
        previous=None; current=start
        while True:
            seen.add(current)
            options=[v for v in neighbors[current] if v!=previous]
            if not options:
                raise ValueError('broken TL matching')
            nxt=options[0]
            previous,current=current,nxt
            if current in indices:
                seen.add(current)
                i,j=indices[start],indices[current]
                result[i]=j; result[j]=i
                break
    for start in neighbors:
        if start in seen:
            continue
        loops+=1; previous=None; current=start
        while current not in seen:
            seen.add(current)
            nxt=next((v for v in neighbors[current] if v!=previous),neighbors[current][0])
            previous,current=current,nxt
    return tuple(result),loops


def compose(n,m,p,left,right):
    answer={}
    for a,ca in left.items():
        for b,cb in right.items():
            target,loops=compose_matching(n,m,p,a,b)
            answer[target]=answer.get(target,R(0))+ca*cb*delta**loops
    return {k:v for k,v in answer.items() if v}


def tensor(n,m,p,q,left,right):
    answer={}
    def ll(i):return i if i<n else n+p+i-n
    def rr(i):return n+i if i<p else n+p+m+i-p
    for a,ca in left.items():
        for b,cb in right.items():
            target=[None]*(n+m+p+q)
            for match,mapping in ((a,ll),(b,rr)):
                for i,j in enumerate(match):target[mapping(i)]=mapping(j)
            target=tuple(target)
            answer[target]=answer.get(target,R(0))+ca*cb
    return {k:v for k,v in answer.items() if v}


def identity(n):return {tuple(list(range(n,2*n))+list(range(n))):R(1)}


@lru_cache(None)
def jw(n):
    if n==0:return {():R(1)}
    first=tensor(n-1,n-1,1,1,jw(n-1),identity(1))
    if n==1:return first
    matching=list(next(iter(identity(n))))
    i,j=n-2,n-1
    matching[i]=j;matching[j]=i;matching[n+i]=n+j;matching[n+j]=n+i
    e={tuple(matching):R(1)}
    correction=compose(n,n,n,first,compose(n,n,n,e,first))
    answer=dict(first); coefficient=KL.Delta(n-2)/KL.Delta(n-1)
    for k,c in correction.items():answer[k]=answer.get(k,R(0))-coefficient*c
    return {k:v for k,v in answer.items() if v}


@lru_cache(None)
def vertex(a,b,c):
    """Unnormalized KL trivalent map c -> a tensor b."""
    if not KL.admissible(a,b,c):return {}
    k=(a+b-c)//2; matching=[None]*(a+b+c)
    for i in range(k):
        x,y=c+a-1-i,c+a+i
        matching[x]=y;matching[y]=x
    ports=list(range(a-k))+list(range(a+k,a+b))
    for i,j in enumerate(ports):matching[i]=c+j;matching[c+j]=i
    projected=tensor(a,a,b,b,jw(a),jw(b))
    return compose(c,a+b,a+b,projected,compose(c,c,a+b,{tuple(matching):R(1)},jw(c)))


def dagger(n,m,morphism):
    def mapping(i):return m+i if i<n else i-n
    answer={}
    for match,value in morphism.items():
        target=[None]*(n+m)
        for i,j in enumerate(match):target[mapping(i)]=mapping(j)
        answer[tuple(target)]=value
    return answer


@lru_cache(None)
def braiding_eigenvalue(a,b,c):
    """For the color-two core, derive braiding by actual 6j reassociation.

    Color two is the channel-two summand of 1 tensor 1. A two-dimensional
    fusion calculation moves the other strand past that summand. No colored
    crossing projection is cabled into a geometric crossing diagram.
    """
    if (a,b) not in ((1,2),(2,1)):
        return KL.twist(a,b,c)
    braid=KL.ColouredBraid(3,1)
    if (a,b)==(1,2):
        vector={(i,c):KL.recouple(1,1,2,c,1,i) for i in (0,2)}
        for position in (1,2):vector=braid.act(vector,position,1)
        answer=vector.get((2,c),R(0))
    else:
        vector={(2,c):R(1)}
        for position in (2,1):vector=braid.act(vector,position,1)
        answer=sum(value*KL.recouple(1,1,i,1,c,2) for (i,_),value in vector.items())
    if answer!=KL.twist(a,b,c):raise ArithmeticError('6j braiding normalization mismatch')
    return answer


@lru_cache(None)
def crossing(a,b):
    """Colored crossing in its fusion channels, then local TL coordinates.

    R_ab = sum_c lambda_ab^c Delta_c/theta(a,b,c) v_ba,c v_ab,c^dagger.
    The equivalent action on a larger fusion tree is F diag(lambda) F^-1.
    """
    answer={}
    for c in range(abs(a-b),a+b+1,2):
        term=compose(a+b,c,a+b,vertex(b,a,c),dagger(c,a+b,vertex(a,b,c)))
        coefficient=braiding_eigenvalue(a,b,c)*KL.Delta(c)/KL.theta(a,b,c)
        for k,value in term.items():answer[k]=answer.get(k,R(0))+coefficient*value
    answer={k:v for k,v in answer.items() if v}
    # Natural output order is reversed in the cyclic disk boundary order.
    n=a+b
    def cyclic(i):return i if i<n else 3*n-1-i
    result={}
    for match,value in answer.items():
        target=[None]*(2*n)
        for i,j in enumerate(match):target[cyclic(i)]=cyclic(j)
        result[tuple(target)]=value
    return result


def component_metadata(curves,colors):
    """Use exactly graph_bracket's crossing enumeration and halfedge convention."""
    segments=[(ci,i,a,b,lay) for ci,c in enumerate(curves) for i,(a,b,lay,_) in enumerate(c.segments())]
    metadata={}; counts=[0]*len(curves)
    for index,(ci,i,a,b,la) in enumerate(segments):
        for cj,j,c,d,lb in segments[index+1:]:
            if ci==cj and (j==i+1 or i==0 and j==len(curves[ci].v)-1):continue
            point=seg_intersection(a,b,c,d)
            if point is None:continue
            def height(layer,p,q):
                if not isinstance(layer,tuple):return layer
                return layer[0]+(point[0]-p[0])/(q[0]-p[0])*(layer[1]-layer[0])
            over=height(la,a,b)>height(lb,c,d)
            metadata[len(metadata)]=(colors[cj],colors[ci]) if over else (colors[ci],colors[cj])
            counts[ci]+=1;counts[cj]+=1
    return metadata,[colors[i] for i,n in enumerate(counts) if not n]


def simplify_uncolored(edges,metadata):
    """R1/R2 only where all incident colors are one; keep colored kernels intact."""
    factor=Poly.const()
    while True:
        changed=False
        for h,(dest,w) in list(edges.items()):
            if metadata[h[0]]!=(1,1):continue
            nxt=(dest[0],(dest[1]+1)%4)
            if nxt==h and w==(0,0):
                others=[(h[0],j) for j in range(4) if (h[0],j) not in (h,dest)]
                edges,loops=G.reconnect(edges,{h[0]},[(h,dest),tuple(others)])
                loops.remove((0,0))
                exponent=-3 if {h[1],dest[1]} in ({0,1},{2,3}) else 3
                factor=factor*G.factor_loops(loops)*Poly.const(-1,exponent)
                changed=True;break
            if nxt not in edges or metadata[nxt[0]]!=(1,1):continue
            d2,w2=edges[nxt];end=(d2[0],(d2[1]+1)%4)
            if end==h and h[0]!=nxt[0] and G.add(w,w2)==(0,0) and h[1]%2==dest[1]%2:
                verts={h[0],nxt[0]}
                edges,loops=G.reconnect(edges,verts,[((v,j),(v,j+2)) for v in verts for j in (0,1)])
                factor=factor*G.factor_loops(loops)
                changed=True;break
        if not changed:return edges,factor


def step(key,ports,pair,edges,done):
    conn={}
    for a,b,u,w in key:conn[a]=(b,(u,w));conn[b]=(a,(-u,-w))
    for h in ports:
        d,w,v=edges[h]
        if v not in done:conn[h]=(d,w);conn[d]=(h,G.neg(w))
    loops=[]
    for i,j in enumerate(pair):
        if i>j:continue
        a,b=ports[i],ports[j];aa,wa=conn[a];bb,wb=conn[b]
        del conn[a];del conn[b]
        if aa==b:loops.append(wa)
        else:
            w=G.add(G.neg(wa),wb);conn[aa]=(bb,w);conn[bb]=(aa,G.neg(w))
    return tuple((a,b,*w) for a,(b,w) in sorted(conn.items()) if a<b),loops


def annular(color,z):
    a,b=P(1),P(z)
    for _ in range(color):a,b=b,z*b-a
    return a


def encode_poly(value):
    return [[*map(int,m),str(c)] for m,c in sorted(value.dict().items())]


def decode_poly(record):
    return P({tuple(row[:3]):R(row[3]) for row in record})


def evaluate(curves,colors,progress=False,store=None,task=None,max_states=None):
    """Return the full formal relative polynomial in Q(A)[x,xprime,y]."""
    edges,loops=G.from_curves(curves)
    metadata,loopcolors=component_metadata(curves,colors)
    original_crossings=len(metadata)
    if len(metadata)!=len(edges)//4:raise ValueError('crossing enumeration mismatch')
    if len(loopcolors)!=len(loops):raise ValueError('loop enumeration mismatch')
    edges,factor=simplify_uncolored(edges,metadata)
    vertices=sorted({v for v,h in edges}); ren={v:i for i,v in enumerate(vertices)}
    metadata={ren[v]:metadata[v] for v in vertices}
    edges={(ren[v],h):((ren[u],j),w) for (v,h),((u,j),w) in edges.items()}
    order=G.crossing_order(edges)
    bundled={}; ports={}; allocation={}; count=0
    for v in range(len(vertices)):
        a,b=metadata[v]; colors4=(a,b,a,b); ports[v]=[]
        for h,n in enumerate(colors4):
            allocation[v,h]=list(range(count,count+n));count+=n
            ports[v]+=allocation[v,h]
    for (v,h),((u,j),w) in edges.items():
        aa,bb=allocation[v,h],allocation[u,j]
        if len(aa)!=len(bb):raise ValueError('colored edge has incompatible ends')
        for a,b in zip(aa,reversed(bb)):bundled[a]=(b,w,u)
    states={():P(1)};done=set();peak=1;start=0
    if store is not None:
        if task is None:raise ValueError('checkpoint task identity required')
        slots=store.slots(task,'frontier')
        if slots:
            start=max(map(int,slots)); snapshot=store.get(task,'frontier',start)
            if snapshot['layer']!=start or start>len(order):raise ValueError('invalid frontier checkpoint')
            states={tuple(tuple(edge) for edge in key):decode_poly(value) for key,value in snapshot['states']}
            peak=snapshot['peak'];done=set(order[:start])
    mon={(0,0):P(delta),(1,0):xx,(0,1):xp,(1,1):yy}
    for index in range(start,len(order)):
        v=order[index]
        new={}
        for key,value in states.items():
            for pair,coefficient in crossing(*metadata[v]).items():
                target,closed=step(key,ports[v],pair,bundled,done)
                scalar=P(coefficient)
                for u,w in closed:
                    if (abs(u),abs(w)) not in mon:raise ValueError('non-simple resolved loop')
                    scalar*=mon[abs(u),abs(w)]
                new[target]=new.get(target,P(0))+value*scalar
        states={k:v for k,v in new.items() if v};done.add(v);peak=max(peak,len(states))
        if store is not None and ((index+1)%5==0 or index+1==len(order) or (max_states is not None and len(states)>max_states)):
            store.put(task,'frontier',index+1,{'layer':index+1,'peak':peak,
                      'states':[[key,encode_poly(value)] for key,value in sorted(states.items())]})
        if max_states is not None and len(states)>max_states:
            raise RuntimeError('formal fusion state guard; complete frontier saved')
        if progress and (index%5==0 or index+1==len(order)):
            print('formal fusion layer',index+1,'/',len(order),'states',len(states),flush=True)
    answer=states.get((),P(0))
    answer*=sum(c*A**e*xx**a*xp**b*yy**d for (e,a,b,d),c in factor.d.items())
    for (u,w),color in zip(loops,loopcolors):answer*=annular(color,mon[abs(u),abs(w)])
    return answer,{'original_crossings':original_crossings,'fusion_vertices':len(order),
                   'maximum_color':max(colors),'peak_states':peak,
                   'global_fusion_tree':False,'cable_crossings_generated':False}
