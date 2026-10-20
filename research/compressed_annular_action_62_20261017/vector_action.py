"""Apply the fixed annular circuit to a whole shared frontier at once."""
from capped_action import A,C
import compact_packed as P
import compact_boundary as B
import packed_polynomial_burden as K


def pack(poly):
    out={}
    for m,c in poly.items():K.add_shift(out,{(0,0):(0,1,32,1)},m,c)
    return out


class VectorAction:
    def __init__(self,edges,count,reverse=False):
        self.edges=edges;self.count=count;self.reverse=reverse;self.images={}
        done={-i-1-(count if reverse else 0) for i in range(count)};self.initial_boundary=B.boundary(edges,done);self.plans=[]
        for v in A.order_vertices(edges):
            self.plans.append(B.make_plan(edges,done,v));done.add(v)
    def apply(self,values):
        start={}
        for key,poly in values.items():
            pairs=[]
            for a,b,u,v in key:
                pa,wa=self.edges[a//4-(self.count if self.reverse else 0),0];pb,wb=self.edges[b//4-(self.count if self.reverse else 0),0]
                aa=4*pa[0]+pa[1];bb=4*pb[0]+pb[1]
                w=A.G.add(A.G.add(A.G.neg(wa),(u,v)),wb)
                if aa>bb:aa,bb=bb,aa;w=A.G.neg(w)
                pairs.append((aa,bb,*w))
            target=tuple(sorted(pairs));start[target]=pack(poly)
        f=P.from_legacy(start,self.initial_boundary)
        for plan in self.plans:f,_=P.step(f,plan)
        pool=[K.unpack(p) for p in f.polynomials]
        return {tuple((a+(0 if self.reverse else 4*self.count),b+(0 if self.reverse else 4*self.count),u,v) for a,b,u,v in B.decode(code,f.boundary)):pool[ident] for code,ident in f.states.items()}
