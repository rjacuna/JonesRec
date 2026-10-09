"""Independent checks for affine-height graph contraction and slide framing."""
from math import comb
from skein2disk import bracket as sweep,trefoil_curve
from graph_bracket import (bracket,canonical,decode,from_curves,frontier,
                           factor_loops,Poly,r3_faces,r3)
from le_geometry import as_curve,peripheral
from slide_geometry import slide


def ambient(p):
    result={}
    for (t,a,b,c),coef in p.d.items():
        n=a+b+c
        for k in range(n+1):
            e=t+4*k-2*n
            result[e]=result.get(e,0)+coef*(-1)**n*comb(n,k)
    return {e:c for e,c in result.items() if c}


def classical(p):
    result={}
    for (t,a,b,c),coef in p.d.items():
        key=(a+b,c)
        result[key]=result.get(key,0)+coef*(-1 if t%2 else 1)
    return {m:c for m,c in result.items() if c}

# Agreement with the independently implemented geometric TL sweep.
c=trefoil_curve()
assert bracket([c]).d==sweep([c]).d
# Small diagrams previously checked against the affine-height coordinate sweep.
known={(3,1):26,(5,3):43}
for pm,terms in known.items():
    cs=[as_curve(peripheral(*pm,0)[0])]
    p=bracket(cs)
    assert len(p.d)==terms
    e,loops=from_curves(cs)
    base=factor_loops(loops)*frontier(e,list(range(len(e)//4)))
    assert base.d==p.d
    for step in range(5):
        faces=r3_faces(e)
        if not faces:break
        e=r3(e,faces[step%len(faces)])
        q=factor_loops(loops)*frontier(e,list(range(len(e)//4)))
        assert q.d==p.d
print('PASS independent trefoil evaluation, winding retention, R3 invariance')

expected={
    (3,1):{(0,2):1,(2,1):1,(0,1):1,(2,0):2,(0,0):-2},
    (5,3):{(0,3):1,(2,2):1,(0,2):1,(2,1):3,(0,1):-3,(2,0):2,(0,0):-2}}
for pm,relation in expected.items():
    left,right=slide(*pm)
    a=bracket([as_curve(left)]);b=bracket([as_curve(right)])
    # Both closures are the same blackboard-framed ambient unknot.
    assert ambient(a)==ambient(b)=={-5:1,-1:1}
    assert classical(b-a)==relation
print('PASS slide framing and trefoil/figure-eight character relations')
