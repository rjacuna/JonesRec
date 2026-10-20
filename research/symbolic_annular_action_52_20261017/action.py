"""One geometric annular insertion action over ZZ[A^+/-1,x,y].

No color interpolation, target polynomial, or higher-power seed is used.
"""
from fractions import Fraction as F
import graph_bracket as G
from skein2disk import seg_intersection
from le_geometry import peripheral,as_curve


def rectangle(offset,height):
    return as_curve([(F(1,4)-offset,F(1,4)-offset,height),
                     (F(23,4)+offset,F(1,4)-offset,height),
                     (F(23,4)+offset,F(7,4)+offset,height),
                     (F(1,4)-offset,F(7,4)+offset,height)])


def within(point,offset):
    x,y=point
    return F(1,4)-offset<x<F(23,4)+offset and F(1,4)-offset<y<F(7,4)+offset


def split(slope):
    eps=F(1,10000)
    curves=[as_curve(peripheral(7,5,slope)[0]),rectangle(0,F(1,2)),rectangle(-eps,3),rectangle(eps,4)]
    def inside(point,index):
        verts=curves[index].v
        signs=[(b[0]-a[0])*(point[1]-a[1])-(b[1]-a[1])*(point[0]-a[0]) for a,b in zip(verts,verts[1:]+verts[:1])]
        return all(v>0 for v in signs) or all(v<0 for v in signs)
    edges,loops=G.from_curves(curves)
    if loops:raise ValueError('unexpected unsplit closed component')
    segments=[(ci,i,a,b,lay) for ci,c in enumerate(curves) for i,(a,b,lay,_) in enumerate(c.segments())]
    crosses=[];cuts={2:[],3:[]};info={}
    for n,(ci,i,a,b,la) in enumerate(segments):
        for cj,j,c,d,lb in segments[n+1:]:
            if ci==cj and (j==i+1 or i==0 and j==len(curves[ci].v)-1):continue
            p=seg_intersection(a,b,c,d)
            if p is None:continue
            def height(l,a,b):return l[0]+(p[0]-a[0])/(b[0]-a[0])*(l[1]-l[0]) if isinstance(l,tuple) else l
            over=height(la,a,b)>height(lb,c,d)
            det=(b[0]-a[0])*(d[1]-c[1])-(b[1]-a[1])*(d[0]-c[0])
            hi,hj=((0,2),(1,3) if det>0 else (3,1)) if not over else ((3,1) if det>0 else (1,3),(0,2))
            v=len(crosses);crosses.append((ci,cj,p))
            if cj in cuts:
                assert ci==0
                t=(p[0]-a[0])/(b[0]-a[0]);cuts[cj].append((i,t,v))
                info[v]=(cj,hi,p,a,b)
            else:
                assert ci==0 and cj in (0,1)
                if cj==0:assert inside(p,2)==inside(p,3),'peripheral crossing in annular collar'
    assert len(crosses)==len(edges)//4
    cuts={c:sorted(vs) for c,vs in cuts.items()}
    assert [i for i,t,v in cuts[2]]==[i for i,t,v in cuts[3]],'nonparallel cuts'
    assert all(inside(p,2)==inside(p,3) for p in curves[0].v),'peripheral vertex in collar'
    gaps=[]
    for (i,t,v),(ii,tt,vv) in zip(cuts[2],cuts[3]):
        assert i==ii
        a,b,layer,_=curves[0].segments()[i]
        h=lambda u:layer[0]+u*(layer[1]-layer[0]) if isinstance(layer,tuple) else layer
        gaps.append((h(t)-F(1,2),h(tt)-F(1,2)))
        assert gaps[-1][0]*gaps[-1][1]>0,'core sweep crosses peripheral height'
        assert G.wind(crosses[v][2],crosses[vv][2])==(0,0),'nontrivial radial winding gauge'
    count=len(cuts[2]);labels={v:k for c,vs in cuts.items() for k,(i,t,v) in enumerate(vs)}
    def endpoint(port):
        v,h=port;ci,cj,p=crosses[v]
        if v not in info:
            region='annulus' if cj==1 else ('inner' if inside(p,2) else 'outer')
            return region,port
        cut,hi,p,a,b=info[v]
        if h not in hi:return None
        # Incoming/outgoing infinitesimal direction identifies which side of the cut.
        sign=-1 if h==hi[0] else 1
        q=(p[0]+sign*(b[0]-a[0])*F(1,10**9),p[1]+sign*(b[1]-a[1])*F(1,10**9))
        is_inside=inside(q,cut)
        region=('inner' if is_inside else 'annulus') if cut==2 else ('annulus' if is_inside else 'outer')
        k=labels[v]+(count if cut==3 and region=='annulus' else 0)
        return region,(-k-1,0)
    parts={k:{} for k in ['inner','annulus','outer']}
    for a,(b,w) in edges.items():
        aa,bb=endpoint(a),endpoint(b)
        if aa is None or bb is None:
            assert aa is None and bb is None
            continue
        assert aa[0]==bb[0],(aa,bb,a,b,crosses[a[0]],crosses[b[0]],info.get(a[0]),info.get(b[0]))
        parts[aa[0]][aa[1]]=(bb[1],w)
    return parts,count,{'cut_strands':count,'crossings':{k:len({v for v,h in e if v>=0}) for k,e in parts.items()},
        'collar_epsilon':str(eps),'no_vertices_or_self_crossings_in_collar':True,'core_sweep_height_gaps':[[str(a),str(b)] for a,b in gaps],'radial_identification_winding_zero':True,'paired_cut_segments':[[i,str(t)] for i,t,v in cuts[2]]}


def order_vertices(edges,beam=48):
    vertices=sorted({v for v,h in edges if v>=0});index={v:i for i,v in enumerate(vertices)}
    adj={v:[edges[v,h][0][0] for h in range(4)] for v in vertices}
    states={0:(0,0,0,())}
    for _ in vertices:
        candidates={}
        for mask,(peak,area,cut,path) in states.items():
            for v in vertices:
                bit=1<<index[v]
                if mask&bit:continue
                nxt=cut+sum(1 if u!=v and (u not in index or not(mask&(1<<index[u]))) else -1 if u!=v else 0 for u in adj[v])
                item=max(peak,nxt),area+nxt,nxt,path+(v,)
                key=mask|bit
                if key not in candidates or item<candidates[key]:candidates[key]=item
        states=dict(sorted(candidates.items(),key=lambda z:z[1])[:beam])
    return next(iter(states.values()))[-1] if states else ()


def product(a,b):
    out={}
    for m,c in a.items():
        for n,d in b.items():
            key=tuple(x+y for x,y in zip(m,n));out[key]=out.get(key,0)+c*d
    return {m:c for m,c in out.items() if c}


def accumulate(dst,p):
    for m,c in p.items():dst[m]=dst.get(m,0)+c


def clean(values):
    return {key:{m:c for m,c in p.items() if c} for key,p in values.items() if any(p.values())}


def evaluate_piece(edges):
    edges,factor,counts=G.simplify(edges)
    # Edges with no crossing endpoints must be part of the initial frontier.
    seed=tuple(sorted((4*v+h,4*u+j,*w) for (v,h),((u,j),w) in edges.items() if v<0 and u<0 and (v,h)<(u,j)))
    values={seed:factor.d};done=set();peak=1
    order=order_vertices(edges)
    for v in order:
        new={}
        for key,p in values.items():
            for exponent,pairs in [(-1,((0,1),(2,3))),(1,((0,3),(1,2)))]:
                target,loops=G.step_match(key,v,pairs,edges,done)
                coeff={(a+exponent,b+c,0,d):co for (a,b,c,d),co in G.factor_loops(loops).d.items()}
                accumulate(new.setdefault(target,{}),product(p,coeff))
        values=clean(new);done.add(v);peak=max(peak,len(values))
        if peak>200000:raise RuntimeError('new annular experiment exceeded 200000 states')
    return values,{'crossings_after_simplify':len(order),'simplifications':counts,'peak_states':peak}


def glue(left,right,labels_left,labels_right,output_labels):
    """Glue paired ports; traverse arcs, adding their oriented winding labels."""
    graph={}
    for side,key,labels in [(0,left,labels_left),(1,right,labels_right)]:
        for a,b,u,v in key:
            a=(side,a);b=(side,b)
            graph.setdefault(a,[]).append((b,(u,v)));graph.setdefault(b,[]).append((a,(-u,-v)))
    for a,b in zip(labels_left,labels_right):
        aa=(0,a);bb=(1,b)
        graph.setdefault(aa,[]).append((bb,(0,0)));graph.setdefault(bb,[]).append((aa,(0,0)))
    outputs={point:new for point,new in output_labels.items()}
    used=set();pairs=[];loops=[]
    def walk(start):
        current=start;previous=None;total=(0,0)
        while True:
            used.add(current)
            choices=[(n,w) for n,w in graph[current] if n!=previous]
            if not choices:return current,total
            assert len(choices)==1 or (previous is None and current not in outputs and len(choices)==2),(current,choices)
            nxt,w=choices[0];total=G.add(total,w);previous,current=current,nxt
            if current==start:return current,total
            if current in outputs:
                used.add(current);return current,total
    for start in sorted(outputs):
        if start in used:continue
        end,w=walk(start);assert end in outputs and end!=start
        a,b=outputs[start],outputs[end]
        if a>b:a,b=b,a;w=G.neg(w)
        pairs.append((a,b,*w))
    for start in graph:
        if start in used:continue
        end,w=walk(start);assert end==start
        loops.append(w)
    coeff={}
    for (a,b,c,d),v in G.factor_loops(loops).d.items():
        key=a,b+c,0,d;coeff[key]=coeff.get(key,0)+v
    return tuple(sorted(pairs)),coeff


class InsertionAction:
    def __init__(self,kernel,count):
        self.kernel=kernel;self.count=count;self.images={};self.transitions=0
    def image(self,state):
        if state not in self.images:
            out={};m=self.count
            for key,poly in self.kernel.items():
                target,factor=glue(state,key,[-4*(k+1) for k in range(m)],[-4*(k+1) for k in range(m)],
                    {(1,-4*(m+k+1)):-4*(k+1) for k in range(m)})
                accumulate(out.setdefault(target,{}),product(poly,factor));self.transitions+=1
            self.images[state]=clean(out)
        return self.images[state]
    def apply(self,values):
        out={}
        for state,poly in values.items():
            for target,factor in self.image(state).items():accumulate(out.setdefault(target,{}),product(poly,factor))
        return clean(out)


def close(values,outside,count):
    out={}
    for key,poly in values.items():
        for other,p in outside.items():
            remaining,coeff=glue(key,other,[-4*(k+1) for k in range(count)],[-4*(k+1) for k in range(count)],{})
            assert not remaining
            accumulate(out,product(product(poly,p),coeff))
    return {m:c for m,c in out.items() if c}


def kernel_identity(edges):
    vertices=sorted({v for v,h in edges if v>=0});ren={v:i for i,v in enumerate(vertices)}
    label=lambda v:ren[v] if v>=0 else v
    return tuple(sorted((label(v),h,label(u),j,*w) for (v,h),((u,j),w) in edges.items()))
