"""Polygonal slide closures in Lê's rectangular two-bridge presentation.

These are the two closures of the cut attaching curve. They still need
independent placement of each basis link before higher slide rows are
computed; multiplying their difference by y is not that operation.
"""
from le_geometry import F,arc,crosssection,exact_geometry_data

def cylinder_s(v):
    x,y,z=v
    if z==1:return y
    if y==2:return 3-z
    if z==0:return 5-y
    if y==0:return 5+z
    raise ValueError(v)

def unwrap(vertices):
    out=[]
    for x,y,z in vertices:
        s=cylinder_s((x,y,z))
        if out:
            while s-out[-1][1]>3:s-=6
            while s-out[-1][1]<-3:s+=6
        out.append((x,s))
    return out

def offset(path,sign,delta=F(1,10000)):
    normals=[]
    for (x,s),(xx,ss) in zip(path,path[1:]):
        dx,ds=xx-x,ss-s;norm=max(abs(dx),abs(ds));assert norm
        normals.append((-ds/norm,dx/norm))
    result=[]
    for i,(x,s) in enumerate(path):
        if i==0:n=normals[0]
        elif i==len(path)-1:n=normals[-1]
        else:n=tuple((a+b)/2 for a,b in zip(normals[i-1],normals[i]))
        result.append((x+sign*delta*n[0],s+sign*delta*n[1]))
    return result

def xyz_with_witness(path,depth=F(1,100000)):
    # Homothetic push puts the collar curve just inside the ball.
    out=[]; witness=[]
    for edge,(a,b) in enumerate(zip(path,path[1:])):
        x,s=a;xx,ss=b
        cuts=[F(0),F(1)]
        for j in range(int(min(s,ss))-1,int(max(s,ss))+2):
            if j%6 in (0,2,3,5) and ss!=s and min(s,ss)<j<max(s,ss):cuts.append((j-s)/(ss-s))
        for r in sorted(cuts)[:-1]:
            X=x+r*(xx-x);S=s+r*(ss-s);y,z=crosssection(S)
            out.append(((1-depth)*X+3*depth,(1-depth)*y+depth,(1-depth)*z+depth/2))
            witness.append((edge,r))
    X,S=path[-1];y,z=crosssection(S)
    out.append(((1-depth)*X+3*depth,(1-depth)*y+depth,(1-depth)*z+depth/2))
    witness.append((len(path)-2,F(1)))
    return out,witness


def xyz(path,depth=F(1,100000)):
    return xyz_with_witness(path,depth)[0]


def close_pair(a,b):
    """Close complementary arcs with exactly the same unoriented connector.

    Each endpoint has the same geometric detour in the two closures.
    Coordinate-dependent evaluator perturbations preserve this equality.
    This geometric equality alone does not prove a framed handle slide.
    """
    if a[0] != b[-1] or a[-1] != b[0]:
        raise ValueError('slide arcs must have opposite matching endpoints')
    start,end=a[0],a[-1]
    if start[2]<F(3,4) or end[2]<F(3,4):
        raise ValueError('slide connector must stay above the basis collar')
    connector=[(end[0]+F(1,1000000),end[1],F(3,4)),
               (start[0]+F(2,1000000),start[1],F(3,4))]
    return a+connector,b+list(reversed(connector))

def _boundary(path,delta):
    left=offset(path,1,delta);right=offset(path,-1,delta)
    omega=left+[(path[-1][0]+delta,path[-1][1])]+right[::-1]+[(path[0][0]-delta,path[0][1])]
    return left,right,omega


def slide_with_certificate(p,m, *, initial_width=F(1,10000)):
    """Construct and check the attaching ribbon before returning either closure."""
    from slide_certificate import certify_core,certify_ribbon,reference_writhe
    from slide_clearance import collar_clearance
    from geometry_certificate import certify_polygon
    u,_=arc(p,m,'u');path=unwrap(u)
    certify_core(path)
    # Strict transversality makes the offset a local ribbon for small width.
    for a,b,na,nb in zip(path,path[1:],offset(path,1,F(1)),offset(path,1,F(1))[1:]):
        dx,ds=b[0]-a[0],b[1]-a[1]
        for v,base in ((na,a),(nb,b)):
            nx,ns=v[0]-base[0],v[1]-base[1]
            if dx*ns-ds*nx<=0:
                raise ValueError('offset normal does not give a transverse ribbon')
    delta=F(initial_width)
    if delta <= 0:
        raise ValueError("Ribbon width must be positive")
    reductions=0
    while True:
        left,right,omega=_boundary(path,delta)
        try:
            certificate=certify_ribbon(path,omega)
            boundary=xyz(omega+[omega[0]],F(0))[:-1]
            if not all(0<=x<=6 and 0<=y<=2 and 0<=z<=1 and
                       (x in (0,6) or y in (0,2) or z in (0,1)) for x,y,z in boundary):
                raise ValueError('ribbon leaves the boundary sphere')
            break
        except ValueError:
            delta/=2;reductions+=1
    depth,clearance=collar_clearance(boundary)
    hits=[]
    for j,(a,b) in enumerate(zip(left,left[1:])):
        if min(a[0],b[0])<3<max(a[0],b[0]):
            ss=a[1]+(3-a[0])/(b[0]-a[0])*(b[1]-a[1])
            hits.append((j,(F(3),ss)))
    if len(hits)<2 or hits[0][0]==hits[-1][0]:
        raise ValueError('distinct attaching-curve cuts are required')
    first,last=hits[0],hits[-1]
    if not all(0<cut[1][1]%6<2 for cut in (first,last)):
        raise ValueError('slide endpoints must be on the top face')
    cuts={first[0]:first[1],last[0]:last[1]}
    l=[];positions=[]
    for j,a in enumerate(left):
        l.append(a)
        if j in cuts:positions.append(len(l));l.append(cuts[j])
    omega=l+[(path[-1][0]+delta,path[-1][1])]+right[::-1]+[(path[0][0]-delta,path[0][1])]
    i,j=positions
    a,aw=xyz_with_witness(omega[i:j+1],depth)
    b,bw=xyz_with_witness(omega[j:]+omega[:i+1],depth)
    def subdivided(path,witness):
        return [tuple((1-r)*x+r*y for x,y in zip(path[e],path[e+1]))
                for e,r in witness]
    planar_a=subdivided(omega[i:j+1],aw)
    planar_b=subdivided(omega[j:]+omega[:i+1],bw)
    closures=close_pair(a,b)
    for curve in closures:
        certify_polygon(curve)
    framings=[reference_writhe(curve) for curve in closures]
    if framings[0]!=framings[1]:
        raise ValueError('slide closures have different reference framings')
    certificate.update({'schema':'jonesrec.slide-geometry.v1',
                        'width':str(delta),'width_reductions':reductions,
                        'depth':str(depth),'collar_clearance':clearance,
                        'cuts':[i,j],'boundary_vertices':len(omega),
                        'common_connector_reversed':closures[0][-2:]==closures[1][-2:][::-1],
                        'reference_framings':framings,
                        'construction': exact_geometry_data({
                            'core':path, 'omega':omega,
                            'cut_indices':(i,j), 'push_depth':depth,
                            'left_arc':a, 'right_arc':b,
                            'left_subdivision':aw, 'right_subdivision':bw,
                            'subdivided_cut':{
                                'p':planar_a[0], 'q':planar_a[-1],
                                'between':planar_a[1:-1], 'outside':planar_b[1:-1]},
                            'connector':closures[0][-2:]}),
                        'basis_fixed_region':'[1/8,47/8] x [1/8,15/8] x {1/2}'})
    return closures[0],closures[1],certificate


def slide(p,m):
    left,right,_=slide_with_certificate(p,m)
    return left,right
