"""Existing exact packed kernel on an open tangle, preserving boundary arcs."""
from capped_action import A
import compact_packed as P
import compact_boundary as B
import packed_polynomial_burden as K


def evaluate_piece(edges):
    edges,factor,counts=A.G.simplify(edges)
    seed=tuple(sorted((4*v+h,4*u+j,*w) for (v,h),((u,j),w) in edges.items() if v<0 and u<0 and (v,h)<(u,j)))
    poly={}
    for m,c in K.B.quotient(factor.d).items():K.add_shift(poly,{(0,0):(0,1,32,1)},m,c)
    f=P._owned((),{b'':0},[poly]);done=set();peak=1;order=A.order_vertices(edges)
    for i,v in enumerate(order):
        plan=B.make_plan(edges,done,v);f,stats=P.step(f,plan);done.add(v);peak=max(peak,len(f.states))
        if len(order)>20 and i%10==0:print('Packed open tangle',i+1,'/',len(order),'states',len(f.states),flush=True)
        if peak>200000:raise RuntimeError('open tangle exceeded 200000 states')
    pool=[K.unpack(p) for p in f.polynomials]
    out={tuple(sorted((*seed,*B.decode(code,f.boundary)))):pool[ident] for code,ident in f.states.items()}
    return out,{'crossings_after_simplify':len(order),'simplifications':counts,'peak_states':peak,'packed_arithmetic':True}
