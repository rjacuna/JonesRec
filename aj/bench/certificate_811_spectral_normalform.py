#!/usr/bin/env python3
"""Exact first-label reduction in the actual spectral source frame.

All functions use field arithmetic and bounded products. They can be used
over Q(q,N,H); any large symbolic evaluation must use memory_guard.py.
The executable audit uses small exact rational inputs. No finite field,
Jones-color check, or assumed annihilation identity is used.
"""
from fractions import Fraction as F
from math import prod
import json

from certificate_811_manual_source12 import (
    tensor, matrix_product, scale_matrix, source_label_inverse_k,
    spectral_lambda, spectral_source_label_k_regular, target_row_scalar,
    endpoint_shift_axis_poles, spectral_source_label, spectral_source,
    audit as source_fixture,
)


def zeros(n=12):
    return [0]*n


def add(a,b):
    return [x+y for x,y in zip(a,b)]


def scale(c,a):
    return [c*x for x in a]


def rowmul(a,m):
    return [sum((a[i]*m[i][j] for i in range(len(a))),0) for j in range(len(m[0]))]


def matadd(a,b):
    return [add(x,y) for x,y in zip(a,b)]


def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def root(q,N,key):
    kind,p=key
    return q**p*N if kind == 'minus' else 1/(q**p*N)


def put(poles,key,value):
    poles[key]=add(poles.get(key,zeros()),value)


def spectral_B(q,N,K,H):
    return [[q*(1-K)*(1-q*K),-q*q*K,0],
            [K*(1-q*K)*(1-q*H),q*(1+K-q*K*H),-q*q*K],
            [0,0,q*(1-K/N)*(1-q*q*N*K)]]


def chart_parts(q,N,H):
    """Polynomial and two principal parts of C=(1-qK)^2 M_k."""
    a=q*q*N
    L=1/a
    inf=tensor([[0,0],[0,1]],[[1,0,0],[H-1/q,0,0],[0,0,q]],eye(2))
    cn=tensor([[1/(1-a*N),a/(1-a*N)],[0,0]],spectral_B(q,N,N,H),eye(2))
    cl=tensor([[-N/(L-N),-q*q*N*L/(L-N)],[0,0]],spectral_B(q,N,L,H),eye(2))
    pprime=[[1/N+a,q*q],[0,0]]
    bprime=[[-q*(1+q),-q*q,0],[1-q*H,q*(1-q*H),-q*q],
            [0,0,-q*(1/N+a)]]
    derivative=matadd(tensor(pprime,scale_matrix(q,eye(3)),eye(2)),
                      tensor(eye(2),bprime,eye(2)))
    c0=matadd(matadd(scale_matrix(q,eye(12)),scale_matrix(-1,cn)),scale_matrix(-1,cl))
    c1=matadd(matadd(derivative,scale_matrix(-1/N,cn)),scale_matrix(-1/L,cl))
    c2=scale_matrix(q*q,inf)
    return dict(c0=c0,c1=c1,c2=c2,cn=cn,cl=cl,derivative=derivative,inf=inf)


def spectral_c_inverse(q,N,K,H):
    """Inverse of C(K), at a regular future-plus root."""
    sm=lambda x,sgn: tensor(eye(2),[[1,0,0],[sgn*spectral_lambda(q,x),1,0],[0,0,1]],eye(2))
    inverse=matrix_product(matrix_product(sm(K,1),source_label_inverse_k(q,N,K,H)),sm(q*K,-1))
    return scale_matrix(1/(1-q*K)**2,inverse)


def profile_difference(q,N,H,key,v,parts=None):
    """Exact partial fractions of D[(1-K)^2 v/(1-K/R)]."""
    c=parts or chart_parts(q,N,H)
    R=root(q,N,key)
    kind,p=key
    shifted=(kind,p-1 if kind == 'minus' else p+1)
    T=R/q
    polynomial1=add(scale(-T,rowmul(v,c['c2'])),scale(R,v))
    polynomial0=add(add(scale(-T*T,rowmul(v,c['c2'])),scale(-T,rowmul(v,c['c1']))),
                    scale(-(2*R-R*R),v))
    poles={}
    put(poles,shifted,add(add(rowmul(v,c['c0']),scale(T,rowmul(v,c['c1']))),
                          scale(T*T,rowmul(v,c['c2']))))
    double=zeros()
    for base,matrix in ((('minus',0),c['cn']),(('plus',2),c['cl'])):
        value=rowmul(v,matrix)
        A=root(q,N,base)
        if base == shifted:
            assert base == ('minus',0)
            double=add(double,value)
        else:
            put(poles,base,scale(T/(T-A),value))
            put(poles,shifted,scale(-A/(T-A),value))
    put(poles,key,scale(-(1-R)**2,v))
    return dict(constant=polynomial0,linear=polynomial1,poles=poles,double=double)


def linear_profile(q,N,H,row,parts=None):
    """Eliminate a K-linear row with U=(1-K)^2 v/K; regular at zero."""
    c=parts or chart_parts(q,N,H)
    v=scale(-1,row)
    for beta in range(2):
        v[6+beta]=(row[6+beta]+q*(H-1/q)*row[8+beta])/(q-1)
        v[8+beta]=-row[8+beta]
        v[10+beta]=row[10+beta]/(q*q-1)
    L=1/(q*q*N)
    n=scale(1/(q*N),rowmul(v,c['cn']))
    l=scale(1/(q*L),rowmul(v,c['cl']))
    constant=add(add(scale(1/q,rowmul(v,c['derivative'])),scale(2,v)),scale(-1,add(n,l)))
    return v,dict(constant=constant,linear=row,poles={('minus',0):n,('plus',2):l},double=zeros())


def phi(q,N,K,r,chirality):
    x=0
    diag=1
    for t in range(r):
        nt=q**t*N
        if chirality == 'plus':
            off=q**-2*nt**-2*(1-q**3*nt*nt)/(K-q*nt)
            d=-q**-5*nt**-3*(1-q*q*nt*K)/(K-q*nt)
        else:
            off=nt*K*(1-q**3*nt*nt)/(K-q*nt)
            d=-q**4*nt**3*(1-q*q*nt*K)/(K-q*nt)
        x,diag=x+off*diag,d*diag
    return x


def axis(q,N,K,r):
    return prod((K-q**p*N for p in range(1,r+1)),start=1)/prod(
        (1-q**p*N*K for p in range(2,r+2)),start=q**0)


def vertex_axis(q,N,K,r,t):
    return prod((K-q**p*N for p in range(t+2,r+1)),start=1)/prod(
        (1-q**p*N*K for p in range(t+2,r+2)),start=q**0)


def bare_vertex_poles(q,N,r,t):
    out={}
    for p in range(t+2,r+2):
        L=root(q,N,('plus',p))
        out[p]=prod((L-q**i*N for i in range(t+2,r+1)),start=1)/prod(
            (1-q**i*N*L for i in range(t+2,r+2) if i != p),start=q**0)
    return out


def target_color_factors(q,N,r):
    """H-independent factors of the displayed M107 color row, at one shift."""
    color=prod((-q**6*(q**i*N)**3*(1-q**(i+1)*N)/(1-q**(i+2)*N)
                for i in range(r)),start=q**0)
    ainf=(-1)**r*q**(-r*(r+3)//2)*N**(-r)
    axes=[]
    for p in range(2,r+2):
        L=root(q,N,('plus',p))
        residue=prod((L-q**i*N for i in range(1,r+1)),start=1)/prod(
            (1-q**i*N*L for i in range(2,r+2) if i != p),start=q**0)
        axes.append((p,residue,phi(q,N,L,r,'plus')))
    vertices=[]
    for t in range(r):
        nt=q**t*N
        colorv=q**4*nt*nt*(1-q**3*nt*nt)/(1-q*q*nt)
        colorv*=prod((-q**6*(q**i*N)**3*(1-q**(i+1)*N)/(1-q**(i+2)*N)
                      for i in range(t+1,r)),start=q**0)
        minus,plus=endpoint_shift_axis_poles(q,N,r,t,'plus')
        vertices.append((t,colorv,minus,plus,bare_vertex_poles(q,N,r,t)))
    return color,ainf,axes,vertices


def prepare_target_factors(q,N,coefficients):
    """Bounded, caller-owned reuse across H nodes; no global arithmetic cache."""
    return dict(q=q,N=N,order=len(coefficients)-1,
                shifts={r:target_color_factors(q,N,r)
                        for r,b in enumerate(coefficients) if r and b})


def initial_target(q,N,H,coefficients,factors=None):
    """Complete target partial fractions, with arbitrary fixed b_r."""
    if factors is not None and (factors['q']!=q or factors['N']!=N or
                                factors['order']!=len(coefficients)-1):
        raise ValueError('target factors belong to different parameters or order')
    constant=zeros()
    poles={}
    if coefficients:
        constant[0]=coefficients[0]
    for r,b in enumerate(coefficients):
        if r == 0 or not b:
            continue
        xm=phi(q,N,H,r,'minus')
        ah=axis(q,N,H,r)
        color,ainf,axes,vertices=(target_color_factors(q,N,r) if factors is None
                                  else factors['shifts'][r])
        for beta,ym in enumerate((1,xm)):
            constant[beta]+=b*color*ainf*ah*ym
        for p,residue,xp in axes:
            row=zeros()
            for alpha,xpval in enumerate((1,xp)):
                for beta,xmval in enumerate((1,xm)):
                    row[(alpha*3)*2+beta]=b*color*residue*ah*xpval*xmval
            put(poles,('plus',p),row)
        for t,colorv,minus,plus,bare in vertices:
            vh=vertex_axis(q,N,H,r,t)
            for alpha,mn,pl in ((0,{},bare),(1,minus,plus)):
                for kind,values in (('minus',mn),('plus',pl)):
                    for p,value in values.items():
                        row=zeros()
                        for beta,xmval in enumerate((1,xm)):
                            row[(alpha*3+2)*2+beta]=b*colorv*vh*xmval*value
                        put(poles,(kind,p),row)
    return dict(constant=constant,linear=zeros(),poles=poles,double=zeros())


def evaluate(q,N,K,packet):
    out=add(packet['constant'],scale(K,packet['linear']))
    for key,value in packet['poles'].items():
        out=add(out,scale(1/(1-K/root(q,N,key)),value))
    return add(out,scale(1/(1-K/N)**2,packet['double'])) if any(packet['double']) else out


def reduce_target(q,N,H,coefficients,factors=None):
    """Whole raw-compatible row -> constant, N, N^2, L2 plus exact top."""
    packet=initial_target(q,N,H,coefficients,factors)
    top=evaluate(q,N,N,packet)
    parts=chart_parts(q,N,H)
    profiles=[]
    def subtract(delta,remove=None):
        packet['constant']=add(packet['constant'],scale(-1,delta['constant']))
        packet['linear']=add(packet['linear'],scale(-1,delta['linear']))
        packet['double']=add(packet['double'],scale(-1,delta['double']))
        for key,value in delta['poles'].items():
            if key != remove:
                put(packet['poles'],key,scale(-1,value))
    rmax=len(coefficients)-1
    for p in range(rmax,0,-1):
        key=('minus',p)
        row=packet['poles'].pop(key,zeros())
        R=root(q,N,key)
        v=scale(-1/(1-R)**2,row)
        subtract(profile_difference(q,N,H,key,v,parts),remove=key)
        top=add(top,scale((1-N)**2/(1-N/R),v))
        profiles.append((key,v))
    for p in range(rmax+1,2,-1):
        remove=('plus',p)
        row=packet['poles'].pop(remove,zeros())
        key=('plus',p-1)
        T=root(q,N,remove)
        v=rowmul(row,spectral_c_inverse(q,N,T,H))
        subtract(profile_difference(q,N,H,key,v,parts),remove=remove)
        R=root(q,N,key)
        top=add(top,scale((1-N)**2/(1-N/R),v))
        profiles.append((key,v))
    v,delta=linear_profile(q,N,H,packet['linear'],parts)
    subtract(delta)
    packet['linear']=zeros()
    top=add(top,scale((1-N)**2/N,v))
    profiles.append((('zero',0),v))
    return packet,top,profiles


def double_basis(q,N,H):
    """Four rows spanning the N-double-pole principal coefficient."""
    b=spectral_B(q,N,N,H)
    rows=[]
    a=q*q*N
    for j in range(2):
        for beta in range(2):
            row=zeros()
            for i in range(3):
                row[i*2+beta]=b[j][i]
                row[(3+i)*2+beta]=a*b[j][i]
            rows.append(row)
    return rows


def double_coefficients(q,N,H,row):
    b=spectral_B(q,N,N,H)
    y=[-row[4+beta]/(q*q*N) for beta in range(2)]
    x=[(row[2+beta]-y[beta]*b[1][1])/(-q*q*N) for beta in range(2)]
    return x+y


def compress_spectral_top(q,N,H,row):
    a=q*q*N
    ct=q*q*N*N/((1-q*N)*(1-q*N*H))
    mid=(ct,spectral_lambda(q,N)*ct,1)
    return [sum((row[(alpha*3+i)*2+beta]*left*mi
                 for alpha,left in enumerate((-a,1)) for i,mi in enumerate(mid)),0)
            for beta in range(2)]


def _moment_h_from_pencil(q,N,H,A,B,edge_matrix,compress=None):
    """Linear assembly; also used on principal parts of the h chart."""
    if compress is None:
        compress=lambda row: compress_spectral_top(q,N,H,row)
    parts=chart_parts(q,N,H)
    out=[]
    # Constant k weights: remove the only K-linear term, retaining its top.
    for j in range(12):
        v,delta=linear_profile(q,N,H,B[j],parts)
        constant=add(A[j],scale(-1,delta['constant']))
        n=scale(-1,delta['poles'][('minus',0)])
        l=scale(-1,delta['poles'][('plus',2)])
        edge=compress(scale((1-N)**2/N,v))
        out.append(constant+n+l+[0]*4+edge)
    # Simple poles multiply by K using K/(1-K/R)=R/(1-K/R)-R.
    for pole_kind,R in (('n',N),('l',1/(q*q*N))):
        for j in range(12):
            constant=scale(-R,B[j])
            residue=add(A[j],scale(R,B[j]))
            n=residue if pole_kind == 'n' else zeros()
            l=residue if pole_kind == 'l' else zeros()
            out.append(constant+n+l+[0]*6)
    # Flatness preserves the four-dimensional double-pole row space.
    at_n=matadd(A,scale_matrix(N,B))
    for row in double_basis(q,N,q*H):
        highest=rowmul(row,at_n)
        lower=scale(-N,rowmul(row,B))
        out.append(zeros()+lower+zeros()+double_coefficients(q,N,H,highest)+[0]*2)
    for row in edge_matrix:
        out.append([0]*40+row)
    return out


def h_middle(q,N,K,H):
    return [[(1-H)*(1-q*H),-q*H,0],
            [H*(1-q*H)*(1-q*K)/q,1+H-q*H*K,-q*H],
            [0,0,(1-H/N)*(1-q*q*N*H)]]


def h_cleared_pencil(q,N,H,leaf=None):
    """A+KB=(1-qH)^2 M_h(K,H), including its regular value at H=0."""
    if leaf is None:
        J=(H-N)*(1-q*q*N*H)
        leaf=[[-q*q*N*H*H/J,-N*H/J],[0,1]]
    A=tensor(eye(2),h_middle(q,N,0,H),leaf)
    B=matadd(tensor(eye(2),h_middle(q,N,1,H),leaf),scale_matrix(-1,A))
    return A,B


def moment_h_cleared(q,N,H):
    A,B=h_cleared_pencil(q,N,H)
    edge=[[q*q*H*H,H],[0,(1-H/N)*(1-q*q*N*H)]]
    return _moment_h_from_pencil(q,N,H,A,B,edge)


def moment_h_closure(q,N,H):
    """Exact 42-state h action, with the removable H=0 poles canceled."""
    return scale_matrix(1/(1-q*H)**2,moment_h_cleared(q,N,H))


def moment_h_parts(q,N):
    """Degree-four polynomial and three simple poles of (1-qH)^2 M42.

    Lagrange interpolation is over Q(q,N), in the single dummy variable H.
    Five evaluations suffice by the independently derived degree bound.
    No q or N specialization, prime, or guessed degree is needed.
    """
    a=q*q*N
    roots={'n':N,'l2':1/a,'l1':1/(q*N)}
    residues={}
    for key in ('n','l2'):
        H=roots[key]
        leaf=([[q*q*N*N/(1-a*N),N/(1-a*N)],[0,0]] if key=='n' else
              [[-q*q*N*H*H/(H-N),-N*H/(H-N)],[0,0]])
        A,B=h_cleared_pencil(q,N,H,leaf)
        residues[key]=_moment_h_from_pencil(q,N,H,A,B,[[0,0],[0,0]])
    H=roots['l1']
    A,B=h_cleared_pencil(q,N,H)
    ct=q*q*N*N/(1-q*N)
    def compress_residue(row):
        return [sum((row[(alpha*3+i)*2+beta]*left*middle
                     for alpha,left in enumerate((-a,1))
                     for i,middle in enumerate((ct,ct*spectral_lambda(q,N),0))),0)
                for beta in range(2)]
    edge_residue=_moment_h_from_pencil(q,N,H,A,B,[[0,0],[0,0]],compress_residue)
    residues['l1']=[[0]*40+row[40:42] for row in edge_residue]
    polynomial=[[[0]*42 for _ in range(42)] for _ in range(5)]
    nodes=[-q**0*i for i in range(1,6)]
    for i,H in enumerate(nodes):
        value=moment_h_cleared(q,N,H)
        for key,R in roots.items():
            value=matadd(value,scale_matrix(-1/(1-H/R),residues[key]))
        basis=[q**0]
        for j,node in enumerate(nodes):
            if i==j: continue
            nxt=[0]*(len(basis)+1)
            for k,c in enumerate(basis):
                nxt[k]+=-node*c/(H-node)
                nxt[k+1]+=c/(H-node)
            basis=nxt
        for k,c in enumerate(basis):
            polynomial[k]=matadd(polynomial[k],scale_matrix(c,value))
    return dict(poly=polynomial,poles=residues,roots=roots)


def actual_moments(v,s,h,source):
    q=v**-2
    N,H=q**s,q**h
    out=[F(0)]*42
    doubles=double_basis(q,N,H)
    for k in range(s):
        K=q**k
        z=spectral_source(source(s,k,h),q,K)
        for j in range(12):
            out[j]+=z[j]
            out[12+j]+=z[j]/(1-K/N)
            out[24+j]+=z[j]/(1-q*q*N*K)
        for j,row in enumerate(doubles):
            out[36+j]+=sum((a*b for a,b in zip(row,z)),F(0))/(1-K/N)**2
    edge=source(s,s,h)
    out[40:42]=edge[10:12]
    return out


def spectral_color(q,N,K,H,r):
    """Full r-color source matrix in the spectral frame, by scalar updates."""
    xp=xm=vm=wm=0
    ap=am=rm=1
    for t in range(r):
        nt=q**t*N
        cp=q**-2*nt**-2*(1-q**3*nt*nt)/(K-q*nt)
        dp=-q**-5*nt**-3*(1-q*q*nt*K)/(K-q*nt)
        cm=nt*H*(1-q**3*nt*nt)/(H-q*nt)
        dm=-q**4*nt**3*(1-q*q*nt*H)/(H-q*nt)
        xp,ap=xp+cp*ap,dp*ap
        xm,am=xm+cm*am,dm*am
        rho=-q**6*nt**3*(K-q*nt)*(H-q*nt)*(1-q*nt)/(
            (1-q*q*nt)*(1-q*q*nt*K)*(1-q*q*nt*H))
        birth=q**4*nt*nt*(1-q**3*nt*nt)/(
            (1-q*q*nt)*(1-q*q*nt*K)*(1-q*q*nt*H))
        rm,vm,wm=rho*rm,rho*vm+birth,rho*wm+spectral_lambda(q,q*nt)*birth
    return tensor([[1,xp],[0,ap]],[[rm,0,vm],[0,rm,wm],[0,0,1]],[[1,xm],[0,am]])


def normal_coefficients(q,N,H,packet,top):
    return (packet['constant']+packet['poles'].get(('minus',0),zeros())+
            packet['poles'].get(('plus',2),zeros())+
            double_coefficients(q,N,H,packet['double'])+compress_spectral_top(q,N,H,top))


def moment_k_relations(q,N,H):
    """M136: four exact zero relations on the actual forty-two moments.

    They are the finite sums of D[(1-K)/K*u], where u*C(1/q)=0.
    Each row has a unit pivot at 2,3,8,9, respectively, and zero at
    the other three pivots. No independence of the moments is assumed.
    """
    parts=chart_parts(q,N,H)
    L=1/(q*q*N)
    middle=(1+1/q-H,q**0,-q*N/(1-q*N)**2)
    relations=[]
    for alpha in range(2):
        for beta in range(2):
            u=zeros()
            for j,c in enumerate(middle):u[(alpha*3+j)*2+beta]=c
            constant=add(u,scale(-1,rowmul(u,parts['inf'])))
            n=scale(1/(q*N*(1-q*N)),rowmul(u,parts['cn']))
            l=scale(1/(q*L*(1-q*L)),rowmul(u,parts['cl']))
            top=compress_spectral_top(q,N,H,scale(-(1-N)/N,u))
            relations.append(constant+n+l+[0]*4+top)
    return relations


def quotient_moment_row(q,N,H,row,relations=None):
    """Preserve the actual moment value while clearing four known zero rows."""
    relations=moment_k_relations(q,N,H) if relations is None else relations
    out=list(row)
    for pivot,relation in zip((2,3,8,9),relations):
        if out[pivot]:out=add(out,scale(-out[pivot],relation))
    return out


def polynomial_profile(q,N,H,degree,row,parts):
    """D[(1-K)^2 K^(degree-2) v] for positive degree."""
    if degree == 1:
        v,d=linear_profile(q,N,H,row,parts)
        return v,dict(poly=[d['constant'],d['linear']],poles=d['poles'],double=d['double'])
    qd=q**degree
    v=scale(-1,row)
    for beta in range(2):
        v[6+beta]=(row[6+beta]+qd*(H-1/q)*row[8+beta])/(qd-1)
        v[8+beta]=-row[8+beta]
        v[10+beta]=row[10+beta]/(q*qd-1)
    m=degree-2
    poly=[zeros() for _ in range(degree+1)]
    for j in range(3):
        poly[m+j]=add(poly[m+j],scale(q**m,rowmul(v,parts['c'+str(j)])))
    for j,c in ((m,-1),(m+1,2),(m+2,-1)):
        poly[j]=add(poly[j],scale(c,v))
    poles={}
    for key,matrix in ((('minus',0),parts['cn']),(('plus',2),parts['cl'])):
        R=root(q,N,key)
        value=scale(q**m,rowmul(v,matrix))
        poles[key]=scale(R**m,value)
        for j in range(m):
            poly[j]=add(poly[j],scale(-R**(m-j),value))
    return v,dict(poly=poly,poles=poles,double=zeros())


def reduce_polynomial_packet(q,N,H,initial,max_future):
    """Generalization of reduce_target to polynomial parts of positive degree."""
    poly=[list(r) for r in initial['poly']]
    while len(poly)<2:
        poly.append(zeros())
    packet=dict(poly=poly,poles={k:list(v) for k,v in initial['poles'].items()},double=zeros())
    def value_at(K):
        out=zeros()
        for row in reversed(packet['poly']):
            out=add(scale(K,out),row)
        for key,row in packet['poles'].items():
            out=add(out,scale(1/(1-K/root(q,N,key)),row))
        return out
    top=value_at(N)
    parts=chart_parts(q,N,H)
    profiles=[]
    def subtract(delta,remove=None):
        dpoly=delta.get('poly',[delta.get('constant',zeros()),delta.get('linear',zeros())])
        while len(packet['poly'])<len(dpoly): packet['poly'].append(zeros())
        for j,row in enumerate(dpoly): packet['poly'][j]=add(packet['poly'][j],scale(-1,row))
        packet['double']=add(packet['double'],scale(-1,delta['double']))
        for key,row in delta['poles'].items():
            if key!=remove: put(packet['poles'],key,scale(-1,row))
    for p in range(max_future,0,-1):
        key=('minus',p)
        row=packet['poles'].pop(key,zeros())
        R=root(q,N,key)
        v=scale(-1/(1-R)**2,row)
        subtract(profile_difference(q,N,H,key,v,parts),key)
        top=add(top,scale((1-N)**2/(1-N/R),v))
        profiles.append((key,v))
    for p in range(max_future+1,2,-1):
        remove=('plus',p)
        row=packet['poles'].pop(remove,zeros())
        key=('plus',p-1)
        v=rowmul(row,spectral_c_inverse(q,N,root(q,N,remove),H))
        subtract(profile_difference(q,N,H,key,v,parts),remove)
        top=add(top,scale((1-N)**2/(1-N/root(q,N,key)),v))
        profiles.append((key,v))
    for degree in range(len(packet['poly'])-1,0,-1):
        v,delta=polynomial_profile(q,N,H,degree,packet['poly'][degree],parts)
        subtract(delta)
        packet['poly'][degree]=zeros()
        top=add(top,scale(N**(degree-2)*(1-N)**2,v))
        profiles.append((('degree',degree),v))
    out=dict(constant=packet['poly'][0],linear=zeros(),poles=packet['poles'],double=packet['double'])
    return out,top,profiles


def scalar_poly_eval(poly,K):
    out=0
    for c in reversed(poly): out=out*K+c
    return out


def add_poly_times_scalar_packet(out,index,poly,scalar,weight):
    """Multiply a polynomial by a scalar simple-pole packet, exactly."""
    for i,a in enumerate(poly):
        for j,b in enumerate(scalar['poly']):
            while len(out['poly'])<=i+j: out['poly'].append(zeros())
            out['poly'][i+j][index]+=weight*a*b
    for key,(R,c) in scalar['poles'].items():
        if key not in out['poles']: out['poles'][key]=zeros()
        out['poles'][key][index]+=weight*c*scalar_poly_eval(poly,R)
        if len(poly)<2: continue
        quotient=[0]*(len(poly)-1)
        quotient[-1]=poly[-1]
        for j in range(len(quotient)-2,-1,-1): quotient[j]=poly[j+1]+R*quotient[j+1]
        for j,a in enumerate(quotient):
            while len(out['poly'])<=j: out['poly'].append(zeros())
            out['poly'][j][index]-=weight*R*c*a


def phi_plus_packet(q,N,r):
    poles={}
    for u in range(1,r+1):
        scalar=(-1)**(u-1)*q**((4-3*u*u-5*u)//2)*N**(1-3*u)*(1-q**(2*u+1)*N*N)
        for p in range(1,u+1):
            P=q**p*N
            numerator=prod((1-q**i*N*P for i in range(2,u+1)),start=1)
            denominator=-P*prod((P-q**i*N for i in range(1,u+1) if i!=p),start=q**0)
            key=('minus',p)
            old=poles.get(key,(P,0))[1]
            poles[key]=(P,old+scalar*numerator/denominator)
    return dict(poly=[0],poles=poles)


def axis_color_packet(q,N,r,alpha):
    poles={}
    for p in range(2,r+2):
        L=1/(q**p*N)
        residue=prod((L-q**i*N for i in range(1,r+1)),start=1)/prod(
            (1-q**i*N*L for i in range(2,r+2) if i!=p),start=q**0)
        if alpha: residue*=phi(q,N,L,r,'plus')
        poles[('plus',p)]=(L,residue)
    constant=0 if alpha else (-1)**r*q**(-r*(r+3)//2)*N**(-r)
    return dict(poly=[constant],poles=poles)


def vertex_color_packet(q,N,r,t,alpha):
    if alpha:
        minus,plus=endpoint_shift_axis_poles(q,N,r,t,'plus')
    else:
        minus,plus={},bare_vertex_poles(q,N,r,t)
    poles={('minus',p):(q**p*N,c) for p,c in minus.items()}
    poles.update({('plus',p):(1/(q**p*N),c) for p,c in plus.items()})
    return dict(poly=[0],poles=poles)


def top_strip_packet(q,N,r):
    """All h>s, k<=s strips of color s+r, as a first-label rational row."""
    nr=q**r*N
    unit=zeros(); unit[0]=1
    rowpoly=[unit]
    # Horner sum e0 M0 + e0 M1 M0 + ... + e0 M_(r-1)...M0.
    for j in range(r-1,-1,-1):
        H=q**j*N
        A=spectral_source_label(q,nr,0,H,'h')
        B=matadd(spectral_source_label(q,nr,1,H,'h'),scale_matrix(-1,A))
        nxt=[zeros() for _ in range(len(rowpoly)+1)]
        for i,row in enumerate(rowpoly):
            nxt[i]=add(nxt[i],rowmul(row,A))
            nxt[i+1]=add(nxt[i+1],rowmul(row,B))
        rowpoly=nxt
        if j: rowpoly[0]=add(rowpoly[0],unit)
    H=N
    xm=phi(q,N,H,r,'minus')
    am=prod((-q**4*(q**i*N)**3*(1-q**(i+2)*N*H)/(H-q**(i+1)*N)
             for i in range(r)),start=q**0)
    cm=[[1,xm],[0,am]]
    color=prod((-q**6*(q**i*N)**3*(1-q**(i+1)*N)/(1-q**(i+2)*N)
                for i in range(r)),start=q**0)*axis(q,N,H,r)
    out=dict(poly=[zeros()],poles={})
    for alpha in range(2):
        arp=axis_color_packet(q,N,r,alpha)
        lp=phi_plus_packet(q,N,r) if alpha else dict(poly=[1],poles={})
        for middle in range(3):
            for beta in range(2):
                poly=[row[middle*2+beta] for row in rowpoly]
                for betaout in range(2):
                    c=cm[beta][betaout]
                    if not c: continue
                    if middle<2:
                        add_poly_times_scalar_packet(out,(alpha*3+middle)*2+betaout,poly,arp,c*color)
                    if middle==2:
                        add_poly_times_scalar_packet(out,(alpha*3+2)*2+betaout,poly,lp,c)
                    else:
                        for t in range(r):
                            nt=q**t*N
                            cv=q**4*nt*nt*(1-q**3*nt*nt)/(1-q*q*nt)
                            cv*=prod((-q**6*(q**i*N)**3*(1-q**(i+1)*N)/(1-q**(i+2)*N)
                                      for i in range(t+1,r)),start=q**0)
                            cv*=vertex_axis(q,N,H,r,t)
                            if middle==1: cv*=spectral_lambda(q,q*nt)
                            vp=vertex_color_packet(q,N,r,t,alpha)
                            add_poly_times_scalar_packet(out,(alpha*3+2)*2+betaout,poly,vp,c*cv)
    return out


def right_strip_coefficients(q,N,H,r):
    """All k>s,h<=s strips, against the two base k-top coordinates."""
    a=q*q*N
    ct=q*q*N*N/((1-q*N)*(1-q*N*H))
    middle=(ct,spectral_lambda(q,N)*ct,1)
    basis=[[left*m*(int(beta==b)) for b in range(2)]
           for left in (-a,1) for m in middle for beta in range(2)]
    values=matrix_product(spectral_color(q,N,N,H,r),basis)
    answer=[0,0]
    nr=q**r*N
    for u in range(r):
        values=matrix_product(spectral_source_label_k_regular(q,nr,q**u*N,H),values)
        answer=[x+y for x,y in zip(answer,values[0])]
    return answer


def corner_coefficient(q,N,r):
    """New-new corner square in units of the known base corner G_(1,2,1)."""
    a=q*q*N
    ct=q*q*N*N/((1-q*N)*(1-q*N*N))
    middle=(ct,spectral_lambda(q,N)*ct,1)
    base=[left*m*right for left in (-a,1) for m in middle for right in (-1/a,1)]
    values=[sum((x*y for x,y in zip(row,base)),0) for row in spectral_color(q,N,N,N,r)]
    nr=q**r*N
    total=0
    for u in range(1,r+1):
        values=[sum((x*y for x,y in zip(row,values)),0)
                for row in spectral_source_label_k_regular(q,nr,q**(u-1)*N,N)]
        col=values
        for v in range(r):
            col=[sum((x*y for x,y in zip(row,col)),0)
                 for row in spectral_source_label(q,nr,q**u*N,q**v*N,'h')]
            total+=col[0]
    return total


def whole_target_interior(q,N,H,coefficients,factors=None):
    """The complete H-dependent row, including all new first-label strips."""
    common,top,_=reduce_target(q,N,H,coefficients,factors)
    interior=normal_coefficients(q,N,H,common,top)
    for r,b in enumerate(coefficients):
        if not r or not b: continue
        right=right_strip_coefficients(q,N,H,r)
        interior[40]+=b*right[0]
        interior[41]+=b*right[1]
    return interior


def whole_target_endpoint(q,N,coefficients):
    """H-independent row of the other moving strips and new-new corners."""
    endpoint=[0]*42
    for r,b in enumerate(coefficients):
        if not r or not b: continue
        initial=top_strip_packet(q,N,r)
        packet,top,_=reduce_polynomial_packet(q,N,N,initial,r)
        erow=normal_coefficients(q,N,N,packet,top)
        endpoint=[x+b*y for x,y in zip(endpoint,erow)]
        endpoint[41]+=b*corner_coefficient(q,N,r)
    return endpoint


def whole_target_rows(q,N,H,coefficients):
    """Complete target = sum_h T(H) Psi(h) + E Psi(s), with all boundaries.

    This is an exact assembly, not a claim that the result is zero.
    """
    return whole_target_interior(q,N,H,coefficients),whole_target_endpoint(q,N,coefficients)


def small_inverse(matrix):
    """Adjugate inverse for a block of size at most four; no pivot choices."""
    from itertools import permutations
    n=len(matrix)
    assert 1 <= n <= 4
    def det(a):
        total=0
        for p in permutations(range(len(a))):
            inversions=sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
            total+=(-1)**inversions*prod((a[i][p[i]] for i in range(len(p))),start=1)
        return total
    divisor=det(matrix)
    return [[(-1)**(i+j)*det([[matrix[k][l] for l in range(n) if l != i]
                             for k in range(n) if k != j])/divisor
             for j in range(n)] for i in range(n)]


def spectral_h_inverse(q,N,K,H):
    """Inverse using the two-by-two middle block and triangular leaf block."""
    a=(1-H)*(1-q*H)
    b=-q*H
    c=H*(1-q*H)*(1-q*K)/q
    d=1+H-q*H*K
    e=-q*H
    f=(1-H/N)*(1-q*q*N*H)
    determinant=(1-q*H)*(1-q*H*K)
    invmid=[[d/determinant,-b/determinant,b*e/(determinant*f)],
            [-c/determinant,a/determinant,-a*e/(determinant*f)],
            [0,0,1/f]]
    J=(H-N)*(1-q*q*N*H)
    invleaf=[[-J/(q*q*N*H*H),-1/(q*q*H)],[0,1]]
    return scale_matrix((1-q*H)**2,tensor(eye(2),invmid,invleaf))


def moment_h_inverse_row(q,N,H,row):
    """Solve x*M42=row by two 12-block solves and a rank-four Schur identity.

    The only adjugates are a four-by-four and a two-by-two block. There is
    no 42-dimensional elimination and no parameter-dependent pivot.
    """
    matrix=moment_h_closure(q,N,H)
    L=1/(q*q*N)
    A=spectral_source_label(q,N,0,H,'h')
    B=matadd(spectral_source_label(q,N,1,H,'h'),scale_matrix(-1,A))
    invA=spectral_h_inverse(q,N,0,H)
    invN=spectral_h_inverse(q,N,N,H)
    invL=spectral_h_inverse(q,N,L,H)
    parts=chart_parts(q,N,H)
    dn=scale_matrix(1/(q*N),parts['cn'])
    dl=scale_matrix(1/(q*L),parts['cl'])
    d0=matadd(matadd(scale_matrix(1/q,parts['derivative']),scale_matrix(2,eye(12))),
              scale_matrix(-1,matadd(dn,dl)))
    T=matadd(d0,matadd(scale_matrix(N,matrix_product(matrix_product(dn,invN),B)),
                       scale_matrix(L,matrix_product(matrix_product(dl,invL),B))))
    invS=matadd(invA,scale_matrix(-1/(1-q*H)**2,
                    matrix_product(matrix_product(matrix_product(invA,B),T),invA)))
    double=[m[36:40] for m in matrix[36:40]]
    xd=rowmul(row[36:40],small_inverse(double))
    core=add(row[:36],scale(-1,rowmul(xd,[m[:36] for m in matrix[36:40]])))
    rhs=add(core[:12],add(scale(N,rowmul(rowmul(core[12:24],invN),B)),
                         scale(L,rowmul(rowmul(core[24:36],invL),B))))
    x0=rowmul(rhs,invS)
    xn=rowmul(add(core[12:24],scale(-1,rowmul(rowmul(x0,B),dn))),invN)
    xl=rowmul(add(core[24:36],scale(-1,rowmul(rowmul(x0,B),dl))),invL)
    xc=x0+xn+xl
    edge_rhs=add(row[40:42],scale(-1,rowmul(xc,[m[40:42] for m in matrix[:36]])))
    xe=rowmul(edge_rhs,small_inverse([m[40:42] for m in matrix[40:42]]))
    return xc+xd+xe


def audit():
    counts=dict(chart_decompositions=0,profile_partial_fractions=0,target_partial_fractions=0,
                whole_target_reductions=0,highest_pole_bindings=0,closed_source_coordinates=0,
                spectral_color_coordinates=0,right_strip_bindings=0,corner_bindings=0,
                top_strip_bindings=0,top_strip_reductions=0,block_inverse_coordinates=0,
                second_chart_partial_fraction_coordinates=0)
    for q,N in ((F(1,4),F(1,16)),(F(4,9),F(16,81))):
        parts=moment_h_parts(q,N)
        for H in (0,F(2,3),F(5,7)):
            reconstructed=scale_matrix(0,eye(42))
            for row in reversed(parts['poly']):
                reconstructed=matadd(scale_matrix(H,reconstructed),row)
            for key,R in parts['roots'].items():
                reconstructed=matadd(reconstructed,scale_matrix(1/(1-H/R),parts['poles'][key]))
            assert reconstructed == moment_h_cleared(q,N,H)
            counts['second_chart_partial_fraction_coordinates']+=42*42
    for q,N,H in ((F(1,4),F(1,16),F(2,3)),(F(4,9),F(16,81),F(3,5))):
        for K in (0,N,1/(q*q*N)):
            assert matrix_product(spectral_h_inverse(q,N,K,H),
                                  spectral_source_label(q,N,K,H,'h')) == eye(12)
            counts['block_inverse_coordinates']+=144
        row=[F((-1)**i*(i+1),i+2) for i in range(42)]
        assert rowmul(moment_h_inverse_row(q,N,H,row),moment_h_closure(q,N,H)) == row
        counts['block_inverse_coordinates']+=42
    for q,N,H in ((F(1,4),F(1,16),F(1,4)),(F(4,9),F(16,81),F(4,9))):
        c=chart_parts(q,N,H)
        for K in (F(2,3),F(5,7)):
            expected=scale_matrix((1-q*K)**2,spectral_source_label_k_regular(q,N,K,H))
            actual=matadd(matadd(c['c0'],scale_matrix(K,c['c1'])),scale_matrix(K*K,c['c2']))
            actual=matadd(actual,scale_matrix(1/(1-K/N),c['cn']))
            actual=matadd(actual,scale_matrix(1/(1-q*q*N*K),c['cl']))
            assert actual == expected
            counts['chart_decompositions']+=144
        v=[F(i+1,i+2) for i in range(12)]
        for key in (('minus',1),('minus',3),('plus',2),('plus',4)):
            packet=profile_difference(q,N,H,key,v,c)
            R=root(q,N,key)
            for K in (F(2,3),F(5,7)):
                uq=scale((1-q*K)**2/(1-q*K/R),v)
                u=scale((1-K)**2/(1-K/R),v)
                expected=add(rowmul(uq,spectral_source_label_k_regular(q,N,K,H)),scale(-1,u))
                assert evaluate(q,N,K,packet) == expected
                counts['profile_partial_fractions']+=12
        for order in (1,3,5,13):
            coeffs=[F((-1)**i*(i+1),i+2) for i in range(order+1)]
            initial=initial_target(q,N,H,coeffs)
            reduced,top,profiles=reduce_target(q,N,H,coeffs)
            for K in (F(2,3),F(5,7)):
                raw=target_row_scalar(q,N,K,H,coeffs)
                assert evaluate(q,N,K,initial) == raw
                counts['target_partial_fractions']+=12
                rhs=evaluate(q,N,K,reduced)
                for key,v in profiles:
                    if key[0] == 'zero':
                        uq=scale((1-q*K)**2/(q*K),v)
                        u=scale((1-K)**2/K,v)
                    else:
                        R=root(q,N,key)
                        uq=scale((1-q*K)**2/(1-q*K/R),v)
                        u=scale((1-K)**2/(1-K/R),v)
                    rhs=add(rhs,add(rowmul(uq,spectral_source_label_k_regular(q,N,K,H)),scale(-1,u)))
                assert rhs == raw
                counts['whole_target_reductions']+=12
            assert set(reduced['poles']) <= {('minus',0),('plus',2)}
            coeff=double_coefficients(q,N,H,reduced['double'])
            reconstructed=zeros()
            for x,basis in zip(coeff,double_basis(q,N,H)):
                reconstructed=add(reconstructed,scale(x,basis))
            assert reconstructed == reduced['double']
            counts['highest_pole_bindings']+=12
    for v in (F(2),F(3,2)):
        q=v**-2
        source=source_fixture(v,return_source=True)
        for s in range(1,4):
            N=q**s
            for h in range(s):
                H=q**h
                matrix=moment_h_closure(q,N,H)
                before=actual_moments(v,s,h,source)
                expected=actual_moments(v,s,h+1,source)
                got=[sum((a*b for a,b in zip(row,before)),F(0)) for row in matrix]
                assert got == expected
                counts['closed_source_coordinates']+=42
        dot=lambda a,b: sum((x*y for x,y in zip(a,b)),F(0))
        # These are separate moving-domain source identities, not Jones-window
        # tests. In particular they exercise every boundary, including s=0.
        for s in range(3):
            N=q**s
            for r in range(1,4):
                for h in range(s+1):
                    H=q**h
                    for k in range(s+1):
                        z=spectral_source(source(s,k,h),q,q**k)
                        got=[dot(row,z) for row in spectral_color(q,N,q**k,H,r)]
                        assert got == spectral_source(source(s+r,k,h),q,q**k)
                        counts['spectral_color_coordinates']+=12
                    right=right_strip_coefficients(q,N,H,r)
                    got=dot(right,source(s,s,h)[10:12])
                    expected=sum((source(s+r,k,h)[0] for k in range(s+1,s+r+1)),F(0))
                    assert got == expected
                    counts['right_strip_bindings']+=1
                got=corner_coefficient(q,N,r)*source(s,s,s)[11]
                expected=sum((source(s+r,k,h)[0] for k in range(s+1,s+r+1)
                              for h in range(s+1,s+r+1)),F(0))
                assert got == expected
                counts['corner_bindings']+=1
                initial=top_strip_packet(q,N,r)
                packet,top,_=reduce_polynomial_packet(q,N,N,initial,r)
                got=dot(normal_coefficients(q,N,N,packet,top),actual_moments(v,s,s,source))
                expected=sum((source(s+r,k,h)[0] for k in range(s+1)
                              for h in range(s+1,s+r+1)),F(0))
                assert got == expected
                counts['top_strip_reductions']+=1
                for k in range(s+1):
                    K=q**k
                    row=zeros()
                    for pr in reversed(initial['poly']): row=add(scale(K,row),pr)
                    for key,pr in initial['poles'].items():
                        row=add(row,scale(1/(1-K/root(q,N,key)),pr))
                    got=dot(row,spectral_source(source(s,k,s),q,K))
                    expected=sum((source(s+r,k,h)[0] for h in range(s+1,s+r+1)),F(0))
                    assert got == expected
                    counts['top_strip_bindings']+=1
    return counts


if __name__ == '__main__':
    print(json.dumps(dict(status='spectral_normal_form_transcriptions_passed',counts=audit(),
                         raw_operator_evaluated=False,annihilation_proved=False),indent=2))
