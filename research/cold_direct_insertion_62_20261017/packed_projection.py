"""Exact signature-grouped projection and packed open-annulus application."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'twobridge'),str(ROOT/'research/compressed_annular_action_62_20261017'),str(ROOT/'research/compressed_annular_action_61_20261017')]
from capped_action import A,C
import compact_packed as P
import compact_boundary as B
import packed_polynomial_burden as K
from math import comb

def pack(poly):
    out={}
    for m,c in poly.items():K.add_shift(out,{(0,0):(0,1,32,1)},m,c)
    return out

class PackedAction:
    def __init__(self,edges,count):
        self.edges=edges;self.count=count
        done={-i-1-count for i in range(count)}
        self.boundary=B.boundary(edges,done);self.plans=[]
        for v in A.order_vertices(edges):
            self.plans.append(B.make_plan(edges,done,v));done.add(v)
    def apply(self,values):
        start={}
        for key,p in values.items():
            pairs=[]
            for a,b,u,v in key:
                pa,wa=self.edges[a//4-self.count,0];pb,wb=self.edges[b//4-self.count,0]
                aa=4*pa[0]+pa[1];bb=4*pb[0]+pb[1]
                w=A.G.add(A.G.add(A.G.neg(wa),(u,v)),wb)
                if aa>bb:aa,bb=bb,aa;w=A.G.neg(w)
                pairs.append((aa,bb,*w))
            target=tuple(sorted(pairs));assert target not in start;start[target]=p
        f=P.from_legacy(start,self.boundary)
        for plan in self.plans:f,_=P.step(f,plan)
        return {B.decode(code,f.boundary):f.polynomials[ident] for code,ident in f.states.items()}

class GroupedProjection:
    def __init__(self,inners,count):
        self.inners=inners;self.count=count;self.keys=sorted(set().union(*(set(v) for v in inners.values())))
        self.arrays=[C.arc_arrays(k,count) for k in self.keys]
        self.labels={};self.factors={}
    def signature(self,key):
        if key not in self.labels:
            arc=C.arc_arrays(key,self.count)
            self.labels[key]=tuple(C.loop_signature(arc,other) for other in self.arrays)
        return self.labels[key]
    def factor(self,signature):
        if signature not in self.factors:
            row={}
            for side,values in self.inners.items():
                groups={}
                for key,sig in zip(self.keys,signature):
                    if key in values:A.accumulate(groups.setdefault(sig,{}),values[key])
                total={}
                for (n,a,b),p in groups.items():
                    factor={(2*n-4*k,a,0,b):(-1)**n*comb(n,k) for k in range(n+1)}
                    A.accumulate(total,A.product(p,factor))
                row[side]={m:c for m,c in total.items() if c}
            self.factors[signature]=row
        return self.factors[signature]
    def apply(self,values):
        grouped={}
        for key,p in values.items():K.add_shift(grouped.setdefault(self.signature(key),{}),p,(0,0,0,0),1)
        out={side:{} for side in self.inners}
        for signature,p in grouped.items():
            for side,factor in self.factor(signature).items():
                for m,c in factor.items():K.add_shift(out[side],p,m,c)
        return {side:K.unpack(p) for side,p in out.items()}
