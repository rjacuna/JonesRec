"""Cap-first action with an explicit choice of contraction direction."""
from capped_action import A
from packed_piece import evaluate_piece

class DirectedAction:
    def __init__(self,edges,count):self.edges=edges;self.count=count;self.images={}
    def image(self,state):
        if state not in self.images:
            edges=dict(self.edges)
            for a,b,u,v in state:
                aa=(a//4,0);bb=(b//4,0)
                pa,wa=edges[aa];pb,wb=edges[bb]
                assert pa[0]>=0 and pb[0]>=0
                del edges[aa];del edges[bb]
                w=A.G.add(A.G.add(A.G.neg(wa),(u,v)),wb)
                edges[pa]=(pb,w);edges[pb]=(pa,A.G.neg(w))
            values,stats=evaluate_piece(edges)
            self.images[state]={tuple((a+4*self.count,b+4*self.count,u,v) for a,b,u,v in key):p for key,p in values.items()}
        return self.images[state]
    def apply(self,values):
        out={}
        for key,p in values.items():
            for target,c in self.image(key).items():A.accumulate(out.setdefault(target,{}),A.product(p,c))
        return A.clean(out)
