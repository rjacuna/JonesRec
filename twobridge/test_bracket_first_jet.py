"""Check the trace-word jet against fully expanded quantum brackets."""
import json
from bracket_first_jet import jet,trace,x,y
from graph_bracket import bracket
from le_geometry import as_curve
from slide_geometry import slide
from k811_quantum_slide import TARGET,decode

# Abelian winding zero does not imply that a classical trace is trivial.
assert trace((1,2,-1,-2))==2*x*x+y*y+x*x*y-2
assert trace((1,2,-1,-2))!=2


def expanded_jet(poly):
    p0=sum(c*(-1 if t%2 else 1)*x**(a+b)*y**k for (t,a,b,k),c in poly.d.items())
    p1=sum(c*t*(-1 if (t-1)%2 else 1)*x**(a+b)*y**k for (t,a,b,k),c in poly.d.items())
    return p0,p1

for pm in ((3,1),(5,3)):
    for points in slide(*pm):
        curves=[as_curve(points)]
        assert jet(curves)==expanded_jet(bracket(curves))
data=json.loads(TARGET.read_text())
for side,points in zip(('left','right'),slide(27,17)):
    assert jet([as_curve(points)])==expanded_jet(decode(data[side]))
print('PASS nonabelian trace retention and exact 8_11 first derivatives')
