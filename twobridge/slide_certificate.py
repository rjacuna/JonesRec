"""Exact finite checks for the ribbon used by slide_geometry.

All contacts are checked in the unwrapped cylinder, including its translates.
The predicates are geometric inputs to the Jordan/regular-neighborhood and
framed handle-attachment theorems, never an assertion of a slide equality.
"""
from fractions import Fraction as F
from math import ceil
from geometry_certificate import certified_d2


def edges(points, closed=True):
    return list(zip(points, points[1:] + (points[:1] if closed else [])))


def distance(a,b,c,d):
    if any(max(a[k],b[k]) < min(c[k],d[k]) or
           max(c[k],d[k]) < min(a[k],b[k]) for k in (0,1)):
        return None
    return certified_d2((*a,F(0)),(*b,F(0)),(*c,F(0)),(*d,F(0)))


def require_separated(first, second):
    for a,b in first:
        for c,d in second:
            if distance(a,b,c,d) == 0:
                raise ValueError('ribbon boundary has a contact')


def winding(points, point):
    x,y = point
    result=0
    for a,b in edges(points):
        determinant=(b[0]-a[0])*(y-a[1])-(b[1]-a[1])*(x-a[0])
        if determinant == 0 and all(min(a[k],b[k])<=point[k]<=max(a[k],b[k]) for k in (0,1)):
            raise ValueError('winding point lies on ribbon boundary')
        if a[1]<=y<b[1] and determinant>0:result+=1
        if b[1]<=y<a[1] and determinant<0:result-=1
    return result


def certify_core(core):
    """Reject a nonembedded source before an adaptive-width search starts."""
    es=edges(core,False)
    from slide_admission import chain_check
    if not chain_check(core,False):
        raise ValueError('source arc fails polygonal arc admission')
    if not es or core[0][0]!=1 or core[-1][0]!=5 or core[0][1]%6!=1 or core[-1][1]%6!=1:
        raise ValueError('expected an arc from U to Uprime')
    shifts=ceil((max(s for x,s in core)-min(s for x,s in core))/6)+1
    for i,(a,b) in enumerate(es):
        if a==b:raise ValueError('zero core edge')
        for j,(c,d) in enumerate(es):
            for k in range(-shifts,shifts+1):
                if k==0 and abs(i-j)<=1:continue
                if distance(a,b,(c[0],c[1]+6*k),(d[0],d[1]+6*k))==0:
                    raise ValueError('source arc is not embedded in the cylinder')


def reference_writhe(points):
    """The exact reference convention in u_support.writhe, without Sage."""
    from le_geometry import as_curve
    from skein2disk import seg_intersection
    segments=list(as_curve(points).segments())
    answer=0
    for i,(a,b,la,_) in enumerate(segments):
        for j,(c,d,lb,_) in enumerate(segments[i+1:],i+1):
            if j==i+1 or i==0 and j==len(segments)-1:continue
            point=seg_intersection(a,b,c,d)
            if point is None:continue
            det=(b[0]-a[0])*(d[1]-c[1])-(b[1]-a[1])*(d[0]-c[0])
            za=la[0]+(point[0]-a[0])/(b[0]-a[0])*(la[1]-la[0])
            zb=lb[0]+(point[0]-c[0])/(d[0]-c[0])*(lb[1]-lb[0])
            if not det or za==zb:raise ValueError('ambiguous framing projection')
            answer+=(1 if det>0 else -1)*(1 if za>zb else -1)
    return -answer


def certify_ribbon(core, boundary):
    if len(core)<2 or len(boundary)<3:
        raise ValueError('short ribbon')
    es=edges(boundary)
    for i,(a,b) in enumerate(es):
        if a==b:raise ValueError('zero ribbon edge')
        previous=boundary[i-1]
        u=(previous[0]-a[0],previous[1]-a[1]);v=(b[0]-a[0],b[1]-a[1])
        if u[0]*v[1]==u[1]*v[0] and u[0]*v[0]+u[1]*v[1]>=0:
            raise ValueError('overlapping neighboring ribbon edges')
        for j,(c,d) in enumerate(es[:i]):
            if i==j+1 or i==len(es)-1 and j==0:continue
            if distance(a,b,c,d)==0:raise ValueError('ribbon boundary self-intersection')
    require_separated(edges(core,False),es)
    orientation=winding(boundary,core[0])
    if abs(orientation)!=1 or winding(boundary,core[-1])!=orientation:
        raise ValueError('core is not inside the ribbon disk')
    # A disk and a nontrivial vertical translate cannot contain one another.
    # Disjoint translated boundaries therefore certify disjoint disk interiors.
    height=max(s for x,s in boundary)-min(s for x,s in boundary)
    shifts=ceil(height/F(6))+1
    for k in range(1,shifts+1):
        shifted=[(x,s+6*k) for x,s in boundary]
        require_separated(es,edges(shifted))
    for k in range(-shifts,shifts+1):
        require_separated(edges(core,False),edges([(x,s+6*k) for x,s in boundary]))
    # The top endpoints belong to the disk; the two lower punctures do not.
    punctures=[]
    for x,s in ((F(1),F(1)),(F(5),F(1)),(F(1),F(4)),(F(5),F(4))):
        degree=sum(winding(boundary,(x,s+6*k)) for k in range(-shifts,shifts+1))
        punctures.append(degree)
    if punctures != [orientation,orientation,0,0]:
        raise ValueError('ribbon encloses the wrong punctures')
    from slide_admission import neighborhood_input,periodic_input
    protected=[(F(x),F(4+6*k)) for x in (1,5) for k in range(-shifts,shifts+1)]
    admission=neighborhood_input(core,boundary,protected)
    periodic=periodic_input(boundary)
    return {'closed_boundary_embedded':True,'core_boundary_disjoint':True,
            'core_winding':orientation,'puncture_windings':punctures,
            'periodic_translates_checked':shifts,
            'regular_neighborhood_input':admission,
            'periodic_ribbon_input':periodic,
            'projected_disk_embedded':True}
