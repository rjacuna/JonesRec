"""Rational polygonal diagrams for Le's rectangular two-bridge presentation.

Source: math/0407521 sections 5.1--5.4. The companion arc v is routed
through the gaps between the u strands. Shrinking the resulting knot into
the handlebody gives a peripheral push-off; a helix about the left vertical
strand adjusts its linking number. These are geometric inputs, not evaluated
quantum skein matrices. Surface/blackboard framing conversion must still be
performed when evaluating them.

Run: sage -python twobridge/le_geometry.py
"""
from fractions import Fraction as F
from math import gcd

def crosssection(s):
    s=s%6
    if s<=2:return(s,F(1))
    if s<=3:return(F(2),3-s)
    if s<=5:return(5-s,F(0))
    return(F(0),s-5)

def endpoints(p):
    e=F(2,p+1)
    u={j:j*e for j in range(1,p+1)}
    v={j:(j+F(1,2))*e for j in range(1,p)}
    v[0]=F(4)
    return u,v

def middle_curve(p,m,kind,j):
    u,v=endpoints(p); slots=u if kind=='u' else v
    shift=(p-m)//2
    if kind=='u':
        dest=(j-1+shift)%p+1; start=slots[j]; end=slots[dest]
    else:
        dest=(j+shift)%p; start=slots[j];end=slots[dest]
    while end<start:end+=6
    # A cyclic permutation is represented by its common monotone lift.
    if kind=='v' and j==0 and shift>0:
        end=slots[shift]+6
    breaks=[start]+[F(k) for k in range(int(start)+1,int(end)+1) if k%6 in (0,2,3,5) and start<k<end]+[end]
    points=[]
    for s in breaks:
        r=(s-start)/(end-start) if end!=start else F(0)
        y,z=crosssection(s)
        points.append((1+4*r,y,z))
    if end==start:points=[(F(1),*crosssection(start)),(F(5),*crosssection(end))]
    return dest,points

def arc(p,m,kind):
    start=(p+1)//2 if kind=='u' else 0
    left=start; result=[];seen=set(); pieces=[]
    while True:
        if left in seen:raise ValueError('cycle')
        seen.add(left)
        right,pts=middle_curve(p,m,kind,left)
        result+=pts if not result else pts[1:]
        pieces.append(('middle',left,right))
        if right==start:break
        right2=p+1-right if kind=='u' else p-right
        y1,z1=pts[-1][1:]; y2,z2=endpoints(p)[0 if kind=='u' else 1][right2],F(1)
        assert z1==z2==1 and y1+y2==2
        rad=abs(y1-1)
        result +=[(5+rad,F(1),F(1)),(F(5),y2,F(1))]
        pieces.append(('right',right,right2))
        # invert the middle index permutation
        sh=(p-m)//2
        left2=(right2-1-sh)%p+1 if kind=='u' else (right2-sh)%p
        _,back=middle_curve(p,m,kind,left2)
        assert back[-1]==result[-1]
        result+=list(reversed(back))[1:]
        pieces.append(('middle-back',right2,left2))
        assert left2!=start
        left=p+1-left2 if kind=='u' else p-left2
        y2=endpoints(p)[0 if kind=='u' else 1][left]
        rad=abs(back[0][1]-1)
        result +=[(1-rad,F(1),F(1)),(F(1),y2,F(1))]
        pieces.append(('left',left2,left))
    assert len([k for k in pieces if k[0].startswith('middle')])==p
    return result,pieces

def knot(p,m):
    if not (p > m > 0 and p % 2 == m % 2 == 1 and gcd(p,m) == 1):
        raise ValueError("need coprime positive odd p>m")
    u,uu=arc(p,m,'u');v,vv=arc(p,m,'v')
    # u: U to U'; v: V to V'; connect vertical intervals.
    return u+list(reversed(v)),(uu,vv)

def project_pd(points):
    from skein2disk import seg_intersection
    # Generic projection, including small per-vertex perturbation.
    vs=[]
    for i,(x,y,z) in enumerate(points):
        # Generic plane, height z; invertible shear.
        e=F(1,10**8)
        vs.append((x+F(13,37)*z+((i*17+3)%101)*e,y+F(11,31)*z+((i*i*13+7)%103)*e,z))
    crosses=[]; visits=[]
    for i,a in enumerate(vs):
        b=vs[(i+1)%len(vs)]
        for j in range(i+1,len(vs)):
            if j==i+1 or i==0 and j==len(vs)-1:continue
            c,d=vs[j],vs[(j+1)%len(vs)]
            if max(float(a[0]),float(b[0])) < min(float(c[0]),float(d[0])) or max(float(c[0]),float(d[0])) < min(float(a[0]),float(b[0])) or max(float(a[1]),float(b[1])) < min(float(c[1]),float(d[1])) or max(float(c[1]),float(d[1])) < min(float(a[1]),float(b[1])):continue
            v=seg_intersection(a[:2],b[:2],c[:2],d[:2])
            if v is None:continue
            ti=(v[0]-a[0])/(b[0]-a[0]);tj=(v[0]-c[0])/(d[0]-c[0])
            zi=a[2]+ti*(b[2]-a[2]);zj=c[2]+tj*(d[2]-c[2]);assert zi!=zj
            cid=len(crosses)
            crosses.append((i,j,zi>zj,(b[0]-a[0])*(d[1]-c[1])-(b[1]-a[1])*(d[0]-c[0])))
            visits +=[(i,ti,cid,0),(j,tj,cid,1)]
    visits.sort();N=len(visits); loc={(v[2],v[3]):k for k,v in enumerate(visits)}
    pd=[]
    for k,(i,j,iover,det) in enumerate(crosses):
        ip,jp=loc[k,0],loc[k,1]
        ui,uo,oi,oo=((jp-1)%N,jp,(ip-1)%N,ip) if iover else ((ip-1)%N,ip,(jp-1)%N,jp)
        if (det>0)==iover:oi,oo=oo,oi
        pd.append((ui,oi,uo,oo))
    return pd


def shrunk(points,epsilon=F(1,1000)):
    center=(F(3),F(1),F(1,2))
    return [tuple((1-epsilon)*a+epsilon*c for a,c in zip(v,center)) for v in points]

def linking(first,second):
    from skein2disk import seg_intersection
    def proj(v,i,component):
        x,y,z=v;e=F(1,10**9)
        return (x+F(13,37)*z+((i*17+3+component*41)%101)*e,y+F(11,31)*z+((i*i*13+7+component*43)%103)*e,z)
    fs=[proj(v,i,0) for i,v in enumerate(first)];ss=[proj(v,i,1) for i,v in enumerate(second)]
    signs=[]
    for i,a in enumerate(fs):
        b=fs[(i+1)%len(fs)]
        for j,c in enumerate(ss):
            d=ss[(j+1)%len(ss)]
            if max(float(a[0]),float(b[0])) < min(float(c[0]),float(d[0])) or max(float(c[0]),float(d[0])) < min(float(a[0]),float(b[0])) or max(float(a[1]),float(b[1])) < min(float(c[1]),float(d[1])) or max(float(c[1]),float(d[1])) < min(float(a[1]),float(b[1])):continue
            X=seg_intersection(a[:2],b[:2],c[:2],d[:2])
            if X is None:continue
            ta=(X[0]-a[0])/(b[0]-a[0]);tb=(X[0]-c[0])/(d[0]-c[0])
            diff=(a[2]+ta*(b[2]-a[2]))-(c[2]+tb*(d[2]-c[2]))
            det=(b[0]-a[0])*(d[1]-c[1])-(b[1]-a[1])*(d[0]-c[0])
            assert diff and det
            signs.append(1 if diff*det>0 else -1)
    assert sum(signs)%2==0
    return sum(signs)//2

def peripheral_from_knot(k,slope):
    sh=shrunk(k)
    lk=linking(k,sh)
    # The final edge is the left vertical segment, directed upwards.
    # One positive xy turn of an upward helix changes linking by +1.
    turns=slope-lk
    bottom,top=sh[-1],sh[0]
    r=bottom[0]-1
    assert bottom[1]==top[1]==1 and r==top[0]-1
    if turns:
        circle=[(r,F(0)),(F(0),r),(-r,F(0)),(F(0),-r)]
        for j in range(1,abs(turns)*4):
            xx,yy=circle[(j if turns>0 else -j)%4]
            z=bottom[2]+F(j,abs(turns)*4)*(top[2]-bottom[2])
            sh.append((1+xx,1+yy,z))
    actual=linking(k,sh)
    assert actual==slope,(lk,turns,actual,slope)
    return sh,lk


def as_curve(points, offset=0, perturbation=F(1,10**11)):
    """Encode a rational 3D polygon with affine height on each segment.

    The supplied horizontal perturbation must be small enough to preserve
    the input embedding; this routine does not certify that geometric bound.
    The graph evaluator, rather than the constant-layer sweep, accepts the
    resulting affine-height curve.
    """
    from skein2disk import Curve
    e=perturbation;vs=[]
    for i,(x,y,z) in enumerate(points):
        vs.append((x+((i*17+3+offset*19)%101)*e,
                   y+((i*i*13+7+offset*23)%103)*e,z))
    return Curve([v[:2] for v in vs],
                 [(vs[i][2],vs[(i+1)%len(vs)][2]) for i in range(len(vs))])


def peripheral(p,m,slope):
    return peripheral_from_knot(knot(p,m)[0],slope)


def audit():
    import snappy
    import json
    from pathlib import Path
    points,routes=knot(27,17)
    diagram=snappy.Link(project_pd(points))
    original_crossings=len(diagram.crossings)
    diagram.simplify('global')
    assert len(diagram.crossings)==8
    identified=[str(m) for m in diagram.exterior().identify()]
    assert '8_11(0,0)' in identified
    slopes=[]
    for slope in (0,1):
        push,original_linking=peripheral_from_knot(points,slope)
        assert linking(points,push)==slope
        slopes.append({'meridian_coefficient':slope,'longitude_coefficient':1,
                       'linking_number':slope,'initial_shrink_linking':original_linking,
                       'vertices':[[str(x) for x in v] for v in push],
                       'evaluation_framing':'boundary torus framing; correct blackboard writhe before evaluation'})
    group=snappy.Manifold('8_11').fundamental_group()
    record={'schema':'jonesrec.k811-peripheral-polygon-input.v1',
            'schubert':[27,17],'equivalent_user_denominator':8,
            'geometry':'B1=[0,6]x[0,2]x[0,1]; punctures U=(1,1), Uprime=(5,1)',
            'coordinate_encoding':'exact rational strings',
            'knot_vertices':[[str(x) for x in v] for v in points],
            'arc_routes':routes,'peripheral_curves':slopes,
            'snappy':{'generators':group.generators(),'relators':group.relators(),
                      'meridian':group.meridian(),'longitude':group.longitude(),
                      'identified_complements':identified},
            'checks':{'original_projected_crossings':original_crossings,
                      'simplified_crossings':8,'peripheral_linking_numbers':[0,1]},
            'quantum_skein_matrix_computed':False,
            'remaining':['framing conversion','handle-slide rows','peripheral reduction',
                         'transport oriented quantum action to stored forward-shift convention']}
    target=Path(__file__).resolve().parents[1]/'aj/data/k811_peripheral_diagrams.json'
    target.write_text(json.dumps(record,indent=2)+'\n')
    print('Saved rational peripheral diagrams:',target)
    print('Checked SnapPy complement identification, eight crossings, slopes of linking 0 and 1.')


if __name__=='__main__':
    audit()
