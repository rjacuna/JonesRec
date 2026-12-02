"""Place punctures using face windings, including the choice of exterior."""
from spherogram.links.orthogonal import OrthogonalLinkDiagram, Face


def _interior(poly, grid=None):
    """A point strictly inside an orthogonal face, away from its boundary."""
    grid=poly if grid is None else grid
    xs=sorted({p[0] for p in grid});ys=sorted({p[1] for p in grid})
    edges=list(zip(poly,poly[1:]+poly[:1]))
    best=None
    for x in [(a+b)/2 for a,b in zip(xs,xs[1:])]:
        for y in [(a+b)/2 for a,b in zip(ys,ys[1:])]:
            inside=False
            for (a,b),(c,d) in edges:
                if (b>y)!=(d>y) and x<(c-a)*(y-b)/(d-b)+a:
                    inside=not inside
            if not inside:
                continue
            clearance=float('inf')
            for a,b in edges:
                dx,dy=b[0]-a[0],b[1]-a[1]
                length=dx*dx+dy*dy
                t=max(0,min(1,((x-a[0])*dx+(y-a[1])*dy)/length)) if length else 0
                clearance=min(clearance,(x-a[0]-t*dx)**2+(y-a[1]-t*dy)**2)
            if best is None or clearance>best[0]:
                best=(clearance,[x,y])
    if best is None:
        raise ValueError('No interior point found for a puncture face.')
    return best[1]


def marked_layout(link, weights):
    """Return an orthogonal diagram and punctures in their winding faces."""
    faces=link.faces()
    windings=[tuple(sum(weights[c.crossing.label,(c.strand_index+1)%4][i]
                        for c in face) for i in range(2)) for face in faces]
    active=[any(w[i] for w in windings) for i in range(2)]
    if not any(active):
        return OrthogonalLinkDiagram(link),[]
    total=tuple(int(a) for a in active)
    candidates=[j for j,w in enumerate(windings) if w==total and
                all(all(v in (0,-1) for v in other)
                    for k,other in enumerate(windings) if k!=j)]
    if len(candidates)!=1:
        raise ValueError('Face windings do not determine a unique punctured-plane exterior.')
    outer=candidates[0]
    targets={}
    for i in range(2):
        if active[i]:
            matches=[k for k,w in enumerate(windings) if k!=outer and w[i]==-1]
            if len(matches)!=1:
                raise ValueError('A puncture must lie in exactly one bounded face.')
            targets[i+1]=matches[0]

    class MarkedOrthogonal(OrthogonalLinkDiagram):
        def __init__(self, source):
            self.link=source.copy()
            list.__init__(self,[Face(self.link,f) for f in self.link.faces()])
            self[outer].exterior=True
            self.face_network=self.flow_networkx()
            self.bend()
            self.orient_edges()
            self.edges=sum([list(f) for f in self],[])
            self.repair_components()

    layout=MarkedOrthogonal(link)
    emb=layout.orthogonal_rep().basic_grid_embedding()
    xmax=max(a for a,b in emb.values());ymax=max(b for a,b in emb.values())
    def screen(c):
        a,b=emb[c]
        return [10*(a+1),10*(ymax-b+1)] if xmax>=ymax else [10*(b+1),10*(a+1)]
    dots=[]
    for puncture,k in targets.items():
        poly=[screen(c.crossing) for c in layout[k]]
        point=_interior(poly,[screen(c) for c in emb])
        # Use distinct interior positions when the punctures share a face.
        # The grid reservation below supplies the actual separation.
        if any(d['point']==point for d in dots):
            right=min(screen(c)[0] for c in emb if screen(c)[0]>point[0])
            point=[point[0]+(right-point[0])/2,point[1]]
        dots.append({'id':puncture,'point':point})
    return layout,dots


def reserve_puncture_squares(points, dots, *, half_size=20, margin=4):
    """Open grid rows/columns around invisible square obstacles.

    The maps are strictly increasing on each axis. They preserve every
    crossing and face, while opening only the gaps adjacent to punctures.
    No local detour can introduce a new crossing or change a winding.
    """
    if not dots:return points,dots
    from bisect import bisect_right
    def axis_map(axis):
        centers={d['point'][axis] for d in dots}
        levels=sorted({p[axis] for p in points}|centers)
        mapped=[levels[0]]
        for a,b in zip(levels,levels[1:]):
            reserved=half_size*((a in centers)+(b in centers))
            mapped.append(mapped[-1]+max(b-a,reserved+margin if reserved else b-a))
        def transform(value):
            i=min(bisect_right(levels,value)-1,len(levels)-2)
            return mapped[i]+(value-levels[i])*(mapped[i+1]-mapped[i])/(levels[i+1]-levels[i])
        return transform
    fx,fy=axis_map(0),axis_map(1)
    points=[[fx(x),fy(y)] for x,y in points]
    reserved=[]
    for d in dots:
        x,y=fx(d['point'][0]),fy(d['point'][1])
        reserved.append(dict(d,point=[x,y],label='0' if d['id']==1 else "0′",
                             keepout=[x-half_size,y-half_size,x+half_size,y+half_size]))
    return points,reserved


def rectangle_clearance(a, b, rectangle):
    """Distance from an orthogonal line segment to an axis-aligned rectangle."""
    from math import hypot
    left,bottom,right,top=rectangle
    dx=max(left-max(a[0],b[0]),min(a[0],b[0])-right,0)
    dy=max(bottom-max(a[1],b[1]),min(a[1],b[1])-top,0)
    return hypot(dx,dy)
