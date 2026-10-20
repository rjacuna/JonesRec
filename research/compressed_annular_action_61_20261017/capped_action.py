"""Apply an annular insertion after gluing its outer cap state first.

Avoid expanding the 2^16 annular kernel before observability reduction.
"""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'research/compressed_annular_action_52_20261017'),str(ROOT/'research/symbolic_annular_action_52_20261017')]
import compress as C
A=C.A


class CappedAction:
    def __init__(self,edges,count):self.edges=edges;self.count=count;self.images={};self.image_stats=[]
    def image(self,state):
        if state not in self.images:
            edges=dict(self.edges)
            for a,b,u,v in state:
                # Outer matching labels 0..m-1 become annular labels m..2m-1.
                aa=(a//4-self.count,0);bb=(b//4-self.count,0)
                pa,wa=edges[aa];pb,wb=edges[bb]
                assert pa[0]>=0 and pb[0]>=0
                del edges[aa];del edges[bb]
                w=A.G.add(A.G.add(A.G.neg(wa),(u,v)),wb)
                edges[pa]=(pb,w);edges[pb]=(pa,A.G.neg(w))
            values,stats=A.evaluate_piece(edges)
            self.images[state]=values;self.image_stats.append(stats)
        return self.images[state]
    def apply(self,values):
        out={}
        for key,p in values.items():
            for target,c in self.image(key).items():A.accumulate(out.setdefault(target,{}),A.product(p,c))
        return A.clean(out)


def relation(channels):
    one={(0,0,0,0):1};chi=[{(0,0,0,1):-1},one]
    for r in range(1,channels+1):
        factor=[{(0,0,0,2):1,(8*r,0,0,0):1,(0,0,0,0):-2,(-8*r,0,0,0):1},
                {(4*r,0,0,1):-1,(-4*r,0,0,1):-1},one]
        out=[{} for _ in range(len(chi)+2)]
        for i,p in enumerate(chi):
            for j,q in enumerate(factor):A.accumulate(out[i+j],A.product(p,q))
        chi=[{m:c for m,c in p.items() if c} for p in out]
    return chi


def projection(basis,inners,count):
    from math import comb
    outer=sorted(set().union(*(set(v) for v in basis)));inner=sorted(set().union(*(set(v) for v in inners.values())))
    arrays={k:C.arc_arrays(k,count) for k in set(outer+inner)}
    gram=[[C.loop_signature(arrays[o],arrays[i]) for i in inner] for o in outer]
    outputs={}
    for side,values in inners.items():
        weights={}
        for o,signatures in zip(outer,gram):
            groups={}
            for i,sig in zip(inner,signatures):
                if i in values:A.accumulate(groups.setdefault(sig,{}),values[i])
            val={}
            for (n,a,b),p in groups.items():
                delta={(2*n-4*k,a,0,b):(-1)**n*comb(n,k) for k in range(n+1)}
                A.accumulate(val,A.product(p,delta))
            weights[o]={m:c for m,c in val.items() if c}
        coords=[]
        for row in basis:
            val={}
            for k,p in row.items():A.accumulate(val,A.product(p,weights[k]))
            coords.append({m:c for m,c in val.items() if c})
        outputs[side]=coords
    return outputs,{'gram_rows':len(outer),'gram_columns':len(inner),'gram_pairs':len(outer)*len(inner)}
