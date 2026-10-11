"""Independent rational adjoint, mutation rejection, durable replay."""
import tempfile
from pathlib import Path
from math import prod
from sage.all import PolynomialRing
from kernel_pole_unboil import PoleUnboiler
from figure_eight_unboil import K,q,x
from six_three_unboil import read_operator,adjoint
from skein_store import Store


def check():
    h=read_operator('C');u=PoleUnboiler(K,q,x,h['coefficients'],h['order'])
    with tempfile.TemporaryDirectory() as directory:
        store=Store(Path(directory)/'check.sqlite')
        def save(j,c):store.put('test','coefficient',j,c)
        a=u.decompose(save=save)
        calls=[]
        replay=u.decompose(load=lambda j:store.get('test','coefficient',j),save=lambda *args:calls.append(args))
        assert a==replay and not calls
    assert u.verify(a)
    P=PolynomialRing(K,'s');s=P.gen();F=P.fraction_field()
    H=[sum(F(c)*q**e*s**j for b,j,e,c in h['coefficients'] if b==i) for i in range(u.d+1)]
    r=1/(s**u.a*prod(s-q**b*x for b in range(u.m)))
    plus=lambda xx:s*(xx-1)*(xx-1/(q*s))/((xx-s)*(xx-1/q))
    minus=lambda xx:(xx-q*s)*(xx-1)/((xx-q)*(xx*s-1))
    ratios={0:F(1)}
    for j in range(1,u.positive+1):ratios[j]=ratios[j-1]*plus(q**(j-1)*x)
    for j in range(1,u.negative+1):ratios[-j]=ratios[1-j]*minus(q**(1-j)*x)
    assert sum(c*ratios[j] for c,j in zip(a,range(-u.negative,u.positive+1)))==adjoint(H,r)
    for changed in (0,u.negative):
        bad=list(a);bad[changed]+=1
        try:u.verify(bad)
        except ValueError:pass
        else:raise AssertionError('corrupted coefficient accepted')
    print('PASS independent exact 6_3 adjoint; immutable checkpoint replay; pole and constant corruption rejected',flush=True)


if __name__=='__main__':check()
