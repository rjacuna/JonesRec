"""Exact triangle-removal isotopies relative to fixed obstacle segments.

An accepted triangle meets the remaining link/obstacles only at its permitted
adjacent vertices. Barycentric interval clipping handles coplanar segments.
The returned move log records every triangle and its checked segment count.
Framing is recalibrated from the simplified diagram's writhe by the caller.
"""
from fractions import Fraction as F
from geometry_certificate import sub,dot


def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])


def meets_triangle(a,b,c,d,e,allowed=()):
    # Bounding-box separation is exact and avoids most rational work.
    if any(max(a[i],b[i],c[i])<min(d[i],e[i]) or max(d[i],e[i])<min(a[i],b[i],c[i]) for i in range(3)):return False
    u,v=sub(b,a),sub(c,a);normal=cross(u,v)
    if normal==(0,0,0):raise ValueError('degenerate triangle')
    D,E=dot(normal,sub(d,a)),dot(normal,sub(e,a))
    uu,uv,vv=dot(u,u),dot(u,v),dot(v,v);det=uu*vv-uv*uv
    def bary(p):
        w=sub(p,a);wu,wv=dot(w,u),dot(w,v)
        x=(wu*vv-wv*uv)/det;y=(wv*uu-wu*uv)/det
        return (x,y,1-x-y)
    if D or E:
        if D==E:return False
        r=D/(D-E)
        if not 0<=r<=1:return False
        p=tuple(d[i]+r*(e[i]-d[i]) for i in range(3))
        if min(bary(p))<0:return False
        return p not in allowed
    lo,hi=F(0),F(1)
    bd,be=bary(d),bary(e)
    for x,y in zip(bd,be):
        slope=y-x
        if not slope:
            if x<0:return False
        elif slope>0:lo=max(lo,-x/slope)
        else:hi=min(hi,-x/slope)
    if lo>hi:return False
    if lo==hi:
        p=tuple(d[i]+lo*(e[i]-d[i]) for i in range(3))
        return p not in allowed
    return True


def simplify_polygon(points,obstacles=(),verbose=False):
    points=[tuple(map(F,p)) for p in points];moves=[]
    while len(points)>3:
        n=len(points);changed=False
        # Shorten the longest detours first, deterministically.
        order=sorted(range(n),key=lambda i:float(dot(sub(points[i-1],points[i]),sub(points[i-1],points[i]))+dot(sub(points[(i+1)%n],points[i]),sub(points[(i+1)%n],points[i]))-dot(sub(points[i-1],points[(i+1)%n]),sub(points[i-1],points[(i+1)%n]))),reverse=True)
        for i in order:
            a,b,c=points[i-1],points[i],points[(i+1)%n]
            if cross(sub(b,a),sub(c,a))==(0,0,0):
                # Removing a middle collinear vertex changes no geometric arc.
                if dot(sub(b,a),sub(b,c))<=0:
                    moves.append({'vertex':i,'triangle':[list(map(str,p)) for p in (a,b,c)],'collinear':True});points.pop(i);changed=True;break
                continue
            segs=[(points[j],points[(j+1)%n]) for j in range(n) if j not in ((i-1)%n,i)]
            if any(meets_triangle(a,b,c,d,e,allowed=(a,c)) for d,e in segs):continue
            if any(meets_triangle(a,b,c,d,e) for d,e in obstacles):continue
            moves.append({'vertex':i,'triangle':[list(map(str,p)) for p in (a,b,c)],'collinear':False,'checked_segments':len(segs)+len(obstacles)})
            points.pop(i);changed=True;break
        if not changed:break
        if verbose:print('polygon vertices',len(points),flush=True)
    return points,moves


if __name__=='__main__':
    from le_geometry import peripheral,as_curve
    from k811_longitude_first_jet import basis
    import graph_bracket as G
    points=peripheral(13,5,0)[0]
    obstacles=[((F(x),F(1),F(0)),(F(x),F(1),F(1))) for x in (1,5)]
    for curve in basis(30):
        for a,b,layer,_ in curve.segments():obstacles.append(((*a,F(1,2)),(*b,F(1,2))))
    result,moves=simplify_polygon(points,obstacles,verbose=True)
    print('RESULT vertices',len(points),len(result),flush=True)
    edges,loops=G.from_curves([as_curve(result)]);edges,f,removed=G.simplify(edges)
    print('RESULT crossings',len(edges)//4,flush=True)
    from skein_store import Store,digest
    from trefoil_pipeline import DEFAULT_DB
    record={'input':[list(map(str,p)) for p in points],'output':[list(map(str,p)) for p in result],'moves':moves,'obstacles':[list(map(lambda p:list(map(str,p)),seg)) for seg in obstacles]}
    Store(DEFAULT_DB).put(digest(record),'polygon-isotopy',0,record)
