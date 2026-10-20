"""One geometric annular insertion action over ZZ[A^+/-1,x,y].

No color interpolation, target polynomial, or higher-power seed is used.
"""
from fractions import Fraction as F
import graph_bracket as G
from skein2disk import seg_intersection
from le_geometry import peripheral,as_curve


def rectangle(offset,height):
    return as_curve([(F(99,100)-offset,F(99,100)-offset,height),
                     (F(501,100)+offset,F(99,100)-offset,height),
                     (F(501,100)+offset,F(101,100)+offset,height),
                     (F(99,100)-offset,F(101,100)+offset,height)])


def within(point,offset):
    x,y=point
    return F(1,4)-offset<x<F(23,4)+offset and F(1,4)-offset<y<F(7,4)+offset


def split(slope,p=11,b=7):
    eps=F(1,10000)
    curves=[as_curve(peripheral(p,b,slope)[0]),rectangle(0,F(1,2)),rectangle(-eps,3),rectangle(eps,4)]
    def inside(point,index):
        verts=curves[index].v
        signs=[(b[0]-a[0])*(point[1]-a[1])-(b[1]-a[1])*(point[0]-a[0]) for a,b in zip(verts,verts[1:]+verts[:1])]
        return all(v>0 for v in signs) or all(v<0 for v in signs)
    original_core=as_curve([(F(1,4),F(1,4),F(1,2)),(F(23,4),F(1,4),F(1,2)),(F(23,4),F(7,4),F(1,2)),(F(1,4),F(7,4),F(1,2))])
    def in_polygon(point,polygon):
        vs=polygon.v
        signs=[(b[0]-a[0])*(point[1]-a[1])-(b[1]-a[1])*(point[0]-a[0]) for a,b in zip(vs,vs[1:]+vs[:1])]
        assert all(x!=0 for x in signs),'contour touches height-slice obstacle'
        return all(x>0 for x in signs) or all(x<0 for x in signs)
    obstacles=[]
    for a,b,layer,_ in curves[0].segments():
        lo,hi=layer if isinstance(layer,tuple) else (layer,layer)
        if lo==hi:continue
        u=(F(1,2)-lo)/(hi-lo)
        if 0<=u<=1:obstacles.append((a[0]+u*(b[0]-a[0]),a[1]+u*(b[1]-a[1])))
    obstacles += [(F(1),F(1)),(F(5),F(1))]
    assert all(in_polygon(p,original_core)==in_polygon(p,curves[1]) for p in obstacles)
    assert all(in_polygon(p,original_core) for p in curves[1].v),'contour contraction not nested'
    isotopy={'nested_contours':True,'height_slice_obstacles':[[str(x),str(y)] for x,y in obstacles],
              'obstacle_membership_unchanged':True,'core_framing_unchanged':True}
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
    return parts,count,{'contour_isotopy':isotopy,'cut_strands':count,'crossings':{k:len({v for v,h in e if v>=0}) for k,e in parts.items()},
        'collar_epsilon':str(eps),'no_vertices_or_self_crossings_in_collar':True,'core_sweep_height_gaps':[[str(a),str(b)] for a,b in gaps],'radial_identification_winding_zero':True,'paired_cut_segments':[[i,str(t)] for i,t,v in cuts[2]]}
