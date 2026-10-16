"""Lossless boundary matchings with signed winding labels.

Keys refer to positions in a fixed layer boundary. Fast keys use byte lanes;
large endpoint indices or winding labels use unbounded signed varints. No
geometric or winding bound is assumed. Plans and keys are immutable.
"""
from typing import NamedTuple

class Plan(NamedTuple):
    boundary: tuple
    next_boundary: tuple
    old: tuple
    new: tuple
    new_index: tuple
    install: tuple
    smoothings: tuple


def boundary(edges,done):
    return tuple(sorted(4*u+k for (v,h),((u,k),w) in edges.items() if v in done and u not in done))


def make_plan(edges,done,v):
    old=boundary(edges,done);new=boundary(edges,done|{v})
    ports=sorted(set(old)|set(new)|{4*v+j for j in range(4)})
    index={p:i for i,p in enumerate(ports)};to_new={index[p]:i for i,p in enumerate(new)}
    install=[]
    for j in range(4):
        (u,k),w=edges[v,j]
        if u not in done:install.append((index[4*v+j],index[4*u+k],*w))
    smoothings=tuple(tuple((index[4*v+a],index[4*v+b]) for a,b in pairs)
                     for pairs in [((0,1),(2,3)),((0,3),(1,2))])
    return Plan(old,new,tuple(index[p] for p in old),tuple(index[p] for p in new),
                tuple(to_new.get(i,-1) for i in range(len(ports))),tuple(install),smoothings)


def _put(n,out):
    while n>=128:out.append((n&127)|128);n>>=7
    out.append(n)


def _get(data,i):
    n=shift=0
    while True:
        b=data[i];i+=1;n|=(b&127)<<shift
        if b<128:return n,i
        shift+=7


def pack(rows):
    rows=tuple(rows)
    if not rows:return b''
    if all(b<256 and -128<=u<128 and -128<=w<128 for a,b,u,w in rows):
        return bytes([0,*[c for a,b,u,w in rows for c in (b,u+128,w+128)]])
    out=bytearray([1])
    for a,b,u,w in rows:
        for n in (b,2*u if u>=0 else -2*u-1,2*w if w>=0 else -2*w-1):_put(n,out)
    return bytes(out)


def pairs(code,n):
    if n==0:
        if code:raise ValueError('nonempty encoding for empty boundary')
        return
    seen=[False]*n;i=1
    for a in range(n):
        if seen[a]:continue
        if code[0]==0:b,u,w=code[i],code[i+1]-128,code[i+2]-128;i+=3
        elif code[0]==1:
            b,i=_get(code,i);u,i=_get(code,i);w,i=_get(code,i)
            u=(u>>1)^-(u&1);w=(w>>1)^-(w&1)
        else:raise ValueError('bad compact encoding tag')
        if not a<b<n or seen[b]:raise ValueError('not a canonical perfect matching')
        seen[a]=seen[b]=True;yield a,b,u,w
    if i!=len(code):raise ValueError('extra compact bytes')


def encode(key,ports):
    index={p:i for i,p in enumerate(ports)}
    if {p for a,b,u,w in key for p in (a,b)}!=set(ports):raise ValueError('boundary mismatch')
    return pack((index[a],index[b],u,w) for a,b,u,w in key)


def decode(code,ports):
    return tuple((ports[a],ports[b],u,w) for a,b,u,w in pairs(code,len(ports)))


def transition(code,plan,which):
    n=len(plan.new_index);mate=[-1]*n;wx=[0]*n;wy=[0]*n
    for a,b,u,w in pairs(code,len(plan.old)):
        a,b=plan.old[a],plan.old[b];mate[a]=b;mate[b]=a
        wx[a]=u;wy[a]=w;wx[b]=-u;wy[b]=-w
    for a,b,u,w in plan.install:
        mate[a]=b;mate[b]=a;wx[a]=u;wy[a]=w;wx[b]=-u;wy[b]=-w
    loops=[]
    for a,b in plan.smoothings[which]:
        aa,bb=mate[a],mate[b]
        if aa<0 or bb<0:raise ValueError('missing local endpoint')
        if aa==b:loops.append((wx[a],wy[a]))
        else:
            u,w=-wx[a]+wx[b],-wy[a]+wy[b]
            mate[aa]=bb;mate[bb]=aa;wx[aa]=u;wy[aa]=w;wx[bb]=-u;wy[bb]=-w
        mate[a]=mate[b]=-1
    rows=[]
    for a in plan.new:
        b=mate[a]
        if b<0:raise ValueError('unmatched new boundary')
        if a<b:rows.append((plan.new_index[a],plan.new_index[b],wx[a],wy[a]))
    return pack(rows),tuple(loops)
