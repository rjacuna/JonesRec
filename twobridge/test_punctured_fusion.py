"""Essential loops, coordinate interpolation, and checkpoint replay."""
import tempfile
from pathlib import Path
from fractions import Fraction as F
from sage.all import PolynomialRing
from punctured_fusion import compile_morse,evaluate,KL
from k811_longitude_first_jet import basis
from six_three_fused_slide import reconstruct,cut_bound,annulus_certificate
from skein_store import Store


def check():
    A=KL.A;core=[(*v,F(1,2)) for v in basis(1)[0].v]
    diagram=compile_morse([core]);assert diagram['geometric_perturbation_certified']
    for a,b,c in ((0,0,0),(1,2,1),(1,2,3),(2,2,2)):
        y=-(A**(2*c+2)+A**(-2*c-2))
        for color in (1,2):
            value,stats=evaluate(diagram,[color],a,b,c)
            assert value==(y if color==1 else y*y-1)
            assert not stats['individual_TL_matchings_generated']
    P=PolynomialRing(KL.R,'u');u=P.gen();Y=PolynomialRing(P,'y');y=Y.gen()
    expected=A**(-3)*u**3+(A**2-2)*u*y+y**2+3
    values={(a,b):expected(y=-(A**(4*b+2)+A**(-4*b-2)))(u=(A**(2*a+2)+A**(-2*a-2))**2)
            for a in range(4) for b in range(a+1)}
    assert reconstruct(values,3)==expected
    meridian=[(F(3,5),F(3,5),F(1,2)),(F(7,5),F(3,5),F(1,2)),
              (F(7,5),F(7,5),F(1,2)),(F(3,5),F(7,5),F(1,2))]
    two_loops=compile_morse([meridian,core]);coordinates={}
    for a in range(5):
        for b in range(a+1):coordinates[a,b]=evaluate(two_loops,[2,3],a,a,2*b)[0]
    assert reconstruct(coordinates,4)==(u-1)*(y**3-2*y)
    sheared=compile_morse([meridian,core],F(1,5),True,F(-1,3),F(1,7))
    value,_=evaluate(sheared,[2,3],2,2,2)
    for color,w in zip((2,3),sheared['writhes']):
        value*=((-1)**color*A**(color*(color+2)))**(-w)
    assert value==coordinates[2,1]
    with tempfile.TemporaryDirectory() as directory:
        store=Store(Path(directory)/'test.sqlite')
        first=evaluate(diagram,[2],1,2,3,store,'test')
        second=evaluate(diagram,[2],1,2,3,store,'test')
        assert first==second
    # The source curve deliberately traverses the core annulus at height 1/2.
    bad=[(F(1,4)-F(1,500),F(1,5),F(1,2)),(F(1,4)-F(1,500),F(3,10),F(1,2)),
         (F(0),F(3,10),F(3,5)),(F(0),F(1,5),F(3,5))]
    try:annulus_certificate(bad,5)
    except ValueError:pass
    else:raise AssertionError('intersecting annulus accepted')
    print('PASS essential-loop characters, colored annular basis, triangular coordinate reconstruction, checkpoint replay, annulus rejection',flush=True)


if __name__=='__main__':check()
