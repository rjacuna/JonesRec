"""Constant-distance diagram offsets and explicit underpass gaps."""
from math import hypot


def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def lerp(a,b,t):return tuple(x+t*(y-x) for x,y in zip(a,b))
def intersection(a,b,c,d,*,endpoints=False):
    r,s=sub(b,a),sub(d,c);det=cross(r,s)
    if abs(det)<1e-12:return None
    t,u=cross(sub(c,a),s)/det,cross(sub(c,a),r)/det
    if endpoints:
        return (max(0.,min(1.,t)),max(0.,min(1.,u))) if -1e-8<=t<=1+1e-8 and -1e-8<=u<=1+1e-8 else None
    return (t,u) if 1e-8<t<1-1e-8 and 1e-8<u<1-1e-8 else None

def distance(a,b,p):
    r=sub(b,a);n=r[0]**2+r[1]**2
    t=max(0,min(1,sum(x*y for x,y in zip(sub(p,a),r))/n)) if n else 0
    return hypot(*sub(p,lerp(a,b,t)))

def segments(paths):
    return [(a,b,k,i) for k,p in enumerate(paths) for i,(a,b) in enumerate(zip(p,p[1:]))]

def clearance(paths):
    edges=segments(paths);best=float('inf')
    for j,(a,b,k,i) in enumerate(edges):
        for c,d,l,h in edges[:j]:
            if k==l and (abs(i-h)<=1 or (a==d or b==c)):continue
            if intersection(a,b,c,d):continue # crossing disks are handled by underpass gaps
            gap=min(distance(a,b,c),distance(a,b,d),distance(c,d,a),distance(c,d,b))
            if gap>1e-8:best=min(best,gap)
    return best

def parallel(path,offset):
    """Mitered parallel: every segment has the same perpendicular offset."""
    p=[tuple(map(float,v)) for v in path];closed=p[0]==p[-1]
    if closed:p=p[:-1]
    normals=[]
    for a,b in zip(p,p[1:]+p[:1] if closed else p[1:]):
        dx,dy=sub(b,a);n=hypot(dx,dy);normals.append((-dy/n,dx/n))
    offsets=[offset]*len(normals) if isinstance(offset,(float,int)) else offset
    out=[]
    for i,v in enumerate(p):
        if not closed and i==0:n=tuple(offsets[0]*x for x in normals[0])
        elif not closed and i==len(p)-1:n=tuple(offsets[-1]*x for x in normals[-1])
        else:
            a,b=normals[i-1],normals[i%len(normals)];oa,ob=offsets[i-1],offsets[i%len(normals)]
            det=cross(a,b)
            if abs(det)<1e-10:
                n=(oa*a[0],oa*a[1])
            else:n=((oa*b[1]-ob*a[1])/det,(a[0]*ob-b[0]*oa)/det)
        out.append((v[0]+n[0],v[1]+n[1]))
    return out+[out[0]] if closed else out

def layout(paths):
    """Return parallel tracks and the enlargement preserving input clearance."""
    baseline=clearance(paths)
    if baseline==float('inf'):baseline=.15
    offset=baseline/3
    copies=[parallel(p,offset) for p in paths]
    remaining=clearance(paths+copies)
    return copies,max(2.,baseline/remaining*1.05),baseline,remaining

def cut_underpasses(paths,depths,gap,*,max_gap=None,groups=None,edge_roles=None):
    """Split only the underpassing stroke, using interpolated crossing depth."""
    edges=segments(paths);cuts=[[] for e in edges]
    for j,(a,b,k,i) in enumerate(edges):
        for h,(c,d,l,n) in enumerate(edges[:j]):
            if groups is not None and groups[k]==groups[l]:continue
            if k==l and (abs(i-n)<=1 or (paths[k][0]==paths[k][-1] and {i,n}=={0,len(paths[k])-2})):continue
            hit=intersection(a,b,c,d,endpoints=True)
            if hit is None:continue
            t,u=hit
            za=depths[k][i]+t*(depths[k][i+1]-depths[k][i])
            zb=depths[l][n]+u*(depths[l][n+1]-depths[l][n])
            if abs(za-zb)<1e-10:raise ValueError('Crossing depth is ambiguous.')
            idx,v=(j,t) if za<zb else (h,u)
            aa,bb,_,_=edges[idx]
            first,second=sub(b,a),sub(d,c)
            sine=abs(cross(first,second))/(hypot(*first)*hypot(*second))
            # Gap is measured perpendicular to the overpassing strand,
            # including when the crossing is exactly a PL vertex.
            length=hypot(*sub(bb,aa))
            half_length=gap/sine
            if max_gap is not None:half_length=min(half_length,max_gap)
            r=half_length/length
            cuts[idx].append((max(0,v-r),min(1,v+r)))
    out=[]
    for (a,b,k,i),holes in zip(edges,cuts):
        key = k if edge_roles is None else edge_roles[k][i]
        start=0
        for lo,hi in sorted(holes):
            if lo>start:out.append((key,lerp(a,b,start),lerp(a,b,lo)))
            start=max(start,hi)
        if start<1:out.append((key,lerp(a,b,start),b))
    return out


def parallel_crossing_transition(paths,depths,sine_limit=.15,*,edge_roles=None):
    """Use two parallel approaches and one short transverse connector.

    At shallow crossings only the understrand changes. Its endpoints,
    crossing number and depth order are retained.
    """
    edges=segments(paths);changes={}
    for j,(a,b,k,i) in enumerate(edges):
        for c,d,l,n in edges[:j]:
            hit=intersection(a,b,c,d)
            if hit is None:continue
            t,u=hit;r,s=sub(b,a),sub(d,c)
            if abs(cross(r,s))/(hypot(*r)*hypot(*s))>=sine_limit:continue
            za=depths[k][i]+t*(depths[k][i+1]-depths[k][i])
            zb=depths[l][n]+u*(depths[l][n+1]-depths[l][n])
            if abs(za-zb)<1e-10:raise ValueError('Crossing depth is ambiguous.')
            if za<zb:key=(k,i);aa,bb=a,b;v=t;over=s
            else:key=(l,n);aa,bb=c,d;v=u;over=r
            direction=sub(bb,aa);unit=tuple(x/hypot(*over) for x in over)
            if sum(x*y for x,y in zip(unit,direction))<0:unit=tuple(-x for x in unit)
            normal=(-unit[1],unit[0]);center=lerp(aa,bb,v)
            ha=sum(x*y for x,y in zip(sub(aa,center),normal))
            hb=sum(x*y for x,y in zip(sub(bb,center),normal))
            reach=min(abs(sum(x*y for x,y in zip(sub(p,center),unit))) for p in (aa,bb))
            span=min((abs(ha)+abs(hb))/4,reach/3)
            first=tuple(center[q]-span*unit[q]+ha*normal[q] for q in (0,1))
            second=tuple(center[q]+span*unit[q]+hb*normal[q] for q in (0,1))
            changes.setdefault(key,[]).append((v,first,second))
    result=[];zresult=[];role_result=[]
    for k,path in enumerate(paths):
        row=[path[0]];z=[depths[k][0]];roles=[]
        if edge_roles is not None and len(edge_roles[k])!=len(path)-1:
            raise ValueError('Expected one role per path edge.')
        for i,(a,b) in enumerate(zip(path,path[1:])):
            delta=sub(b,a);length2=sum(x*x for x in delta)
            for _,first,second in sorted(changes.get((k,i),[])):
                for point in (first,second):
                    t=sum(x*y for x,y in zip(sub(point,a),delta))/length2
                    row.append(point);z.append(depths[k][i]+t*(depths[k][i+1]-depths[k][i]))
                    if edge_roles is not None:roles.append(edge_roles[k][i])
            row.append(b);z.append(depths[k][i+1])
            if edge_roles is not None:roles.append(edge_roles[k][i])
        result.append(row);zresult.append(z)
        role_result.append(roles)
    return (result,zresult,role_result) if edge_roles is not None else (result,zresult)

def meridian_steps(turns=1,half_span=.04):
    """A PL turn with parallel runs and two short crossing connectors.

    Triples are axial position, signed transverse offset, and crossing depth.
    """
    if not turns:return [(0.,1.,0.),(1.,1.,0.)]
    count=abs(turns);hand=1 if turns>0 else -1
    h=min(.12,max(.005,half_span))
    pattern=[(0.,1.,0.),(.25-h,1.,1.),(.25+h,-1.,1.),
             (.75-h,-1.,-1.),(.75+h,1.,-1.),(1.,1.,0.)]
    return [((cycle+t)/count,side,hand*depth)
            for cycle in range(count) for t,side,depth in pattern
            if not (cycle and t==0)]
