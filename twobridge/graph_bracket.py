"""Exact Kauffman bracket by graph-frontier contraction in a punctured disk.

Unlike a coordinate sweep, the crossing order is chosen to reduce the number
of open strands. Edge winding labels are retained through each smoothing;
only resolved simple closed loops are classified by their winding. This does
not use winding to identify arbitrary link homotopy classes. Input curves
may have affine height along each segment, encoded by (z_start,z_end).
"""
from fractions import Fraction as F
from skein2disk import Poly, LOOP, MON, seg_intersection
import time

def wind(a,b):
    out=[]
    for px,py in [(F(1),F(1)),(F(5),F(1))]:
        if a[1]<=py<b[1] or b[1]<=py<a[1]:
            xx=a[0]+(py-a[1])*(b[0]-a[0])/(b[1]-a[1])
            out.append((1 if b[1]>a[1] else -1) if xx>px else 0)
        else:out.append(0)
    return tuple(out)
def add(a,b):return(a[0]+b[0],a[1]+b[1])
def neg(a):return(-a[0],-a[1])

class ComponentEdges(dict):
    """Optional display provenance; arithmetic still reads the same edge pairs."""
    def __init__(self, edges, roles):
        super().__init__(edges)
        self.roles=dict(roles)
        assert set(self.roles)==set(self)
        assert all(self.roles[h]==self.roles[d] for h,(d,w) in self.items())
        assert all(self.roles[v,h]==self.roles[v,(h+2)%4] for v,h in self)


def component_data(edges):
    data = ({'component_roles':[[v,h,role] for (v,h),role in sorted(edges.roles.items())]}
            if isinstance(edges,ComponentEdges) else {})
    if hasattr(edges, 'strand_coloring'):
        data['strand_coloring'] = edges.strand_coloring
    return data


def relabel_edges(edges,ren):
    out={(ren[v],h):((ren[u],k),w) for (v,h),((u,k),w) in edges.items()}
    if isinstance(edges,ComponentEdges):
        out=ComponentEdges(out,{(ren[v],h):role for (v,h),role in edges.roles.items()})
    return out


def from_curves(curves, winding=wind, combine=add, inverse=neg, zero=(0,0), *, component_roles=None, segment_roles=None):
    """Compile with additive windings or caller-supplied nonabelian edge words."""
    xs=[];visits=[[] for c in curves];crossing_points=set()
    segs=[(ci,i,a,b,lay) for ci,c in enumerate(curves) for i,(a,b,lay,_) in enumerate(c.segments())]
    def height(layer,a,b,X):
        if not isinstance(layer,tuple):return layer
        r=(X[0]-a[0])/(b[0]-a[0]);return layer[0]+r*(layer[1]-layer[0])
    for ii,(ci,i,a,b,la) in enumerate(segs):
        for cj,j,c,d,lb in segs[ii+1:]:
            if ci==cj and (j==i+1 or i==0 and j==len(curves[ci].v)-1):continue
            if max(float(a[0]),float(b[0])) < min(float(c[0]),float(d[0])) or max(float(c[0]),float(d[0])) < min(float(a[0]),float(b[0])) or max(float(a[1]),float(b[1])) < min(float(c[1]),float(d[1])) or max(float(c[1]),float(d[1])) < min(float(a[1]),float(b[1])):continue
            X=seg_intersection(a,b,c,d)
            if X is None:
                def on_segment(p,r,s):
                    return ((s[0]-r[0])*(p[1]-r[1])==(s[1]-r[1])*(p[0]-r[0])
                            and min(r[0],s[0])<=p[0]<=max(r[0],s[0])
                            and min(r[1],s[1])<=p[1]<=max(r[1],s[1]))
                assert not any((on_segment(a,c,d),on_segment(b,c,d),
                                on_segment(c,a,b),on_segment(d,a,b))), 'nongeneric projected vertex/overlap'
                continue
            assert X not in crossing_points, 'nongeneric multiple crossing'
            crossing_points.add(X)
            ha,hb=height(la,a,b,X),height(lb,c,d,X);assert ha!=hb
            ti=(X[0]-a[0])/(b[0]-a[0]);tj=(X[0]-c[0])/(d[0]-c[0]);iover=ha>hb
            det=(b[0]-a[0])*(d[1]-c[1])-(b[1]-a[1])*(d[0]-c[0])
            idx=len(xs);xs.append((iover,det));
            # Halfedges are ordered CCW, with under-strand incoming=0.
            if not iover:
                hi=(0,2);hj=(1,3) if det>0 else (3,1)
            else:
                hj=(0,2);hi=(3,1) if det>0 else (1,3)
            visits[ci].append((i,ti,idx,hi,X));visits[cj].append((j,tj,idx,hj,X))
    edges={};loops=[];roles={};arc_colors=[];loop_colors=[]
    if component_roles is not None and len(component_roles)!=len(curves):
        raise ValueError('One component role is required per curve.')
    if segment_roles is not None:
        if component_roles is None or len(segment_roles)!=len(curves):
            raise ValueError('Segment colors require component roles and one list per curve.')
        if any(len(colors)!=len(c.v) or any(not isinstance(r,str) for r in colors)
               for c,colors in zip(curves,segment_roles)):
            raise ValueError('One string color role is required per source segment.')
    def color_runs(ci, start, end):
        runs=[];n=len(curves[ci].v)
        while start<end:
            index=start.numerator//start.denominator
            stop=min(end,F(index+1));role=segment_roles[ci][index%n]
            weight=stop-start
            if runs and runs[-1][1]==role:runs[-1][0]+=weight
            else:runs.append([weight,role])
            start=stop
        return [[str(weight),role] for weight,role in runs]
    for ci,vs in enumerate(visits):
        verts=curves[ci].v;n=len(verts)
        if not vs:
            w=zero
            for i,a in enumerate(verts):w=combine(w,winding(a,verts[(i+1)%n]))
            loops.append(w)
            if segment_roles is not None:loop_colors.append(color_runs(ci,F(0),F(n)))
            continue
        vs.sort()
        for k,(i,ti,v,(hin,hout),X) in enumerate(vs):
            j,tj,u,(gin,gout),Z=vs[(k+1)%len(vs)]
            path=[X];h=(i+1)%n
            if i!=j or tj<ti:
                while True:
                    path.append(verts[h])
                    # If i == j and tj < ti, this is the wraparound arc:
                    # traverse the entire polygon before returning to j.
                    # Stopping at j+1 would discard all other edges/windings.
                    if h==j:break
                    h=(h+1)%n
            path.append(Z)
            w=zero
            for a,b in zip(path,path[1:]):w=combine(w,winding(a,b))
            A=(v,hout);B=(u,gin)
            assert A not in edges and B not in edges
            edges[A]=(B,w);edges[B]=(A,inverse(w))
            if component_roles is not None:roles[A]=roles[B]=component_roles[ci]
            if segment_roles is not None:
                start=F(i)+ti;end=F(j)+tj
                if end<=start:end+=n
                runs=color_runs(ci,start,end)
                arc_colors.extend([[*A,runs],[*B,list(reversed(runs))]])
    assert len(edges)==4*len(xs)
    if component_roles is not None:edges=ComponentEdges(edges,roles)
    if segment_roles is not None:
        edges.strand_coloring={'schema':'strand-colors-v1','arcs':sorted(arc_colors),
                               'loops':loop_colors}
    return edges,loops

def canonical(edges):
    """Renumber vertices and normalize winding on a spanning forest."""
    verts=sorted(set(v for v,h in edges));ren={v:i for i,v in enumerate(verts)}
    pot={}
    for root in verts:
        if root in pot:continue
        pot[root]=(0,0);queue=[root]
        for v in queue:
            for h in range(4):
                (a,b),w=edges[v,h]
                if a not in pot:pot[a]=add(pot[v],w);queue.append(a)
    return tuple((ren[v]*4+h,ren[a]*4+b,*add(add(w,pot[v]),neg(pot[a]))) for (v,h),((a,b),w) in sorted(edges.items()))
def decode(key):return{(a//4,a%4):((b//4,b%4),(u,v)) for a,b,u,v in key}

def reconnect(edges,verts,pairs,combine=add,inverse=neg,zero=(0,0)):
    # Remove vertices, connecting their halfedges according to pairs.
    pairing={a:b for a,b in pairs for a,b in [(a,b),(b,a)]}
    removed={h for h in edges if h[0] in verts}
    assert set(pairing)==removed
    out={h:edge for h,edge in edges.items() if h not in removed and edge[0] not in removed}
    used=set();loops=[]
    for start,(current,weight) in edges.items():
        if start in removed or current not in removed or start in out:continue
        total=weight
        while True:
            used.add(current);paired=pairing[current];used.add(paired)
            dest,w=edges[paired];total=combine(total,w)
            if dest not in removed:
                out[start]=(dest,total);out[dest]=(start,inverse(total));break
            current=dest
    for h in sorted(removed):
        if h in used:continue
        cur=h;total=zero
        while True:
            used.add(cur);paired=pairing[cur];used.add(paired)
            dest,w=edges[paired];assert dest in removed
            total=combine(total,w);cur=dest
            if cur==h:break
        loops.append(total)
    assert len(out)==4*(len(edges)//4-len(verts))
    if isinstance(edges,ComponentEdges):
        out=ComponentEdges(out,{h:edges.roles[h] for h in out})
    return out,loops

def factor_loops(ws):
    out=Poly.const()
    for u,v in ws:
        assert abs(u)<=1 and abs(v)<=1,(u,v)
        out=out*MON[abs(u),abs(v)]
    return out

def simplify(edges):
    factor=Poly.const();counts=[0,0]
    while True:
        found=False
        for h,(dest,w) in list(edges.items()):
            # phi = turn counter-clockwise after traversing edge
            nxt=(dest[0],(dest[1]+1)%4)
            if nxt==h and w==(0,0):
                v=h[0];others=[(v,j) for j in range(4) if (v,j) not in (h,dest)]
                assert len(others)==2
                # Preserve the actual strand pairing through the curl.
                edges,loops=reconnect(edges,{v},[(h,dest),tuple(others)])
                # The monogon was retained as a new loop by that pairing;
                # discard it because its contribution is already in -t^±3.
                assert (0,0) in loops,loops
                loops.remove((0,0))
                factor=factor*factor_loops(loops)
                a_loop={h[1],dest[1]} in ({0,1},{2,3})
                factor=factor*Poly.const(-1,-3 if a_loop else 3)
                counts[0]+=1;found=True;break
            if nxt not in edges:continue
            d2,w2=edges[nxt];end=(d2[0],(d2[1]+1)%4)
            if end==h and h[0]!=nxt[0] and add(w,w2)==(0,0) and h[1]%2==dest[1]%2:
                verts={h[0],nxt[0]};pairs=[((v,j),(v,j+2)) for v in verts for j in (0,1)]
                edges,loops=reconnect(edges,verts,pairs)
                factor=factor*factor_loops(loops)
                counts[1]+=1;found=True;break
        if not found:return edges,factor,counts

def r3_faces(edges):
    seen=set();ans=[]
    for h in edges:
        if h in seen:continue
        face=[];cur=h;w=(0,0)
        while cur not in face:
            face.append(cur);seen.add(cur);dest,ww=edges[cur];w=add(w,ww);cur=(dest[0],(dest[1]+1)%4)
        if cur!=h or len(face)!=3 or len({v for v,j in face})!=3 or w!=(0,0):continue
        heads=[(v,(j-1)%4) for v,j in face]
        if sum(j%2 for v,j in heads) not in (1,2):continue
        while heads[1][1]%2!=0 or heads[2][1]%2!=1:heads=heads[1:]+heads[:1]
        ans.append(heads)
    return ans

def r3(edges,face):
    (A,a),(B,b),(C,c)=face;verts={A,B,C};pot={A:(0,0)}
    for _ in range(3):
        for v,j in face:
            h=(v,(j+1)%4);dest,w=edges[h]
            if h[0] in pot and dest[0] in verts:
                val=add(pot[h[0]],w)
                if dest[0] in pot:assert pot[dest[0]]==val
                else:pot[dest[0]]=val
    assert len(pot)==3
    def H(v,j):return(v,j%4)
    old=[H(C,c-1),H(C,c-2),H(A,a-1),H(A,a-2),H(B,b-1),H(B,b-2)]
    new=[H(A,a),H(B,b+1),H(B,b),H(C,c+1),H(C,c),H(A,a+1)]
    mp=dict(zip(old,new));out={}
    for h,(dest,w) in edges.items():
        if h[0] in verts and h not in mp or dest[0] in verts and dest not in mp:continue
        hh=mp.get(h,h);dd=mp.get(dest,dest)
        ww=add(add(w,pot.get(h[0],(0,0))),neg(pot.get(dest[0],(0,0))))
        out[hh]=(dd,ww)
    for h,d in [(H(A,a-1),H(B,b+2)),(H(B,b-1),H(C,c+2)),(H(C,c-1),H(A,a+2))]:
        assert h not in out and d not in out
        out[h]=(d,(0,0));out[d]=(h,(0,0))
    assert len(out)==len(edges) and all(out[d]==(h,neg(w)) for h,(d,w) in out.items())
    if isinstance(edges,ComponentEdges):
        roles={mp.get(h,h):role for h,role in edges.roles.items() if h[0] not in verts or h in mp}
        for (v,j),role in list(roles.items()):roles[v,(j+2)%4]=role
        out=ComponentEdges(out,roles)
    return out

def level_simplify(edges,iterations=10000,seed=42,verbose=False):
    import random
    rng=random.Random(seed);e,f,counts=simplify(edges);best=len(e);seen=set();stalls=0
    for step in range(iterations):
        faces=r3_faces(e)
        rng.shuffle(faces);chosen=None
        for face in faces:
            candidate=r3(e,face);key=canonical(candidate)
            if key not in seen:chosen=candidate;seen.add(key);break
        if chosen is None:
            seen.clear();stalls+=1
            if stalls>50:break
            if not faces:break
            chosen=r3(e,faces[0])
        e,ff,c=simplify(chosen);f=f*ff
        if len(e)<best:
            best=len(e);stalls=0
            if verbose:print('R3 step',step,'crossings',best//4,flush=True)
            seen.clear()
    return e,f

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

def frontier(edges,order,verbose=False,max_states=None,max_terms=None):
    states={():{(0,0,0,0):1}};done=set();st=time.time()
    for idx,v in enumerate(order):
        new={}
        for key,poly in states.items():
            for exp,pair in [(-1,[(0,1),(2,3)]),(1,[(0,3),(1,2)])]:
                kk,loops=step_match(key,v,pair,edges,done)
                fac=Poly.const(1,exp)*factor_loops(loops)
                dst=new.setdefault(kk,{})
                for a,c in poly.items():
                    for b,d in fac.d.items():
                        term=tuple(a[i]+b[i] for i in range(4));dst[term]=dst.get(term,0)+c*d
        states={k:{m:c for m,c in p.items() if c} for k,p in new.items() if any(p.values())};done.add(v)
        if max_states is not None and len(states)>max_states:
            raise RuntimeError('frontier state limit exceeded')
        if max_terms is not None and sum(len(p) for p in states.values())>max_terms:
            raise RuntimeError('frontier term limit exceeded')
        if verbose and (idx%5==0 or idx+1==len(order)):
            print('frontier',idx+1,'of',len(order),'states',len(states),'terms',sum(len(p) for p in states.values()),'seconds',time.time()-st,flush=True)
    assert len(states)==1 and () in states
    return Poly(states[()])


def crossing_order(edges, beam_width=1000, verbose=False):
    """Beam search for a small edge cut, without altering the link diagram."""
    from collections import Counter
    n=len(edges)//4
    if not n:return []
    assert set(v for v,h in edges)==set(range(n))
    adj=[Counter(edges[v,j][0][0] for j in range(4)) for v in range(n)]
    neigh=[sum(1<<u for u in a if u!=v) for v,a in enumerate(adj)]
    beam={0:(0,0,0,(),(1<<n)-1)}
    for step in range(n):
        cand={}
        for mask,(peak,area,cut,path,front) in beam.items():
            options=front
            while options:
                low=options&-options;options-=low;v=low.bit_length()-1
                back=sum(count for u,count in adj[v].items() if mask>>u&1)
                newcut=cut+4-2*back-adj[v].get(v,0)
                newmask=mask|low;score=(max(peak,newcut),area+newcut,newcut)
                old=cand.get(newmask)
                if old is not None and old[:3]<=score:continue
                newfront=((front|neigh[v])&~newmask)
                cand[newmask]=(*score,path+(v,),newfront)
        best=sorted(cand,key=lambda m:cand[m][:3])[:beam_width]
        beam={m:cand[m] for m in best}
    ans=min(beam.values())
    if verbose:print('crossing order: peak cut',ans[0], 'area',ans[1],flush=True)
    return list(ans[3])


def bracket(curves,verbose=False,r3_iterations=0,**limits):
    """Compile and contract a layered diagram; no quotient relation is inferred."""
    edges,loops=from_curves(curves)
    edges,f,counts=simplify(edges)
    if r3_iterations:
        edges,ff=level_simplify(edges,iterations=r3_iterations,verbose=verbose);f=f*ff
    edges=decode(canonical(edges))
    order=crossing_order(edges,verbose=verbose)
    return f*factor_loops(loops)*frontier(edges,order,verbose=verbose,**limits)
