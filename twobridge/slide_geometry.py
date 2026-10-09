"""Polygonal slide closures in Lê's rectangular two-bridge presentation.

These are the two closures of the cut attaching curve. They still need
independent placement of each basis link before higher slide rows are
computed; multiplying their difference by y is not that operation.
"""
from le_geometry import F,arc,crosssection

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

def xyz(path,depth=F(1,100000)):
    # Homothetic push puts the collar curve just inside the ball.
    out=[]
    for a,b in zip(path,path[1:]):
        x,s=a;xx,ss=b
        cuts=[F(0),F(1)]
        for j in range(int(min(s,ss))-1,int(max(s,ss))+2):
            if j%6 in (0,2,3,5) and ss!=s and min(s,ss)<j<max(s,ss):cuts.append((j-s)/(ss-s))
        for r in sorted(cuts)[:-1]:
            X=x+r*(xx-x);S=s+r*(ss-s);y,z=crosssection(S)
            out.append(((1-depth)*X+3*depth,(1-depth)*y+depth,(1-depth)*z+depth/2))
    X,S=path[-1];y,z=crosssection(S)
    out.append(((1-depth)*X+3*depth,(1-depth)*y+depth,(1-depth)*z+depth/2))
    return out

def slide(p,m):
    u,_=arc(p,m,'u');path=unwrap(u)
    left=offset(path,1);right=offset(path,-1)
    # P and Q' are on the upper side of the first and last middle arcs.
    # Cut both points out of the left side at x=3.
    hits=[]
    for j,(a,b) in enumerate(zip(left,left[1:])):
        if min(a[0],b[0])<3<max(a[0],b[0]):
            s=a[1]+(3-a[0])/(b[0]-a[0])*(b[1]-a[1])
            hits.append((j,(F(3),s)))
    first=hits[0];last=hits[-1]
    cuts={first[0]:first[1],last[0]:last[1]}
    l=[];positions=[]
    for j,a in enumerate(left):
        l.append(a)
        if j in cuts:positions.append(len(l));l.append(cuts[j])
    delta=F(1,10000)
    omega=l+[(path[-1][0]+delta,path[-1][1])]+right[::-1]+[(path[0][0]-delta,path[0][1])]
    i,j=positions
    a=xyz(omega[i:j+1]);b=xyz(omega[j:]+omega[:i+1])
    # The interior closing arc is a straight segment at x=3, below the top face.
    def close(v):
        start,end=v[0],v[-1]
        return v+[(end[0]+F(1,1000000),end[1],F(3,4)),(start[0]+F(2,1000000),start[1],F(3,4))]
    return close(a),close(b)
