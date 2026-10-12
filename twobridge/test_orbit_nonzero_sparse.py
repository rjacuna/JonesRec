"""Sparse Laurent orbit checks agree with direct algebra at every collision."""
from sage.all import QQ,PolynomialRing,lcm,ZZ
from newton_trace_intertwiner import orbit_nonzero


def reference(f,power):
    T=f.base_ring();t=T.gen();den=lcm([c.denominator() for c in f.list()])
    terms=[(int(a),int(b),c) for b,co in enumerate(f.list()) for a,c in (co*den).numerator().dict().items()]
    if not terms:raise ValueError('zero')
    a,b,_=terms[0];collisions=set()
    for aa,bb,c in terms[1:]:
        if b==bb:continue
        k=QQ(a-aa)/(power*(bb-b))
        if k in ZZ and k>=0:collisions.add(int(k))
    for k in sorted(collisions):
        if sum(T(c)*t**(aa+power*k*bb) for aa,bb,c in terms)==0:raise ValueError('zero')
    return sorted(collisions)


def check():
    T=PolynomialRing(QQ,'t').fraction_field();t=T.gen();P=PolynomialRing(T,'s');s=P.gen()
    fixtures=[P(1),s-1,s-t**4,(t**2+s)/(t+1),s**2-t**8,
              (s+t**-7)/(t**2+1),s**2+3*t**2*s+5*t**-3,s**4-t**12*s**2+1]
    for power in (-4,-1,1,4):
        for f in fixtures:
            try:expected=reference(f,power)
            except ValueError:
                try:orbit_nonzero(f,power)
                except ValueError:continue
                raise AssertionError('missed orbit zero')
            assert orbit_nonzero(f,power)['collision_indices_checked']==expected
    # Many colliding monomials, with a surviving coefficient at every index.
    large=P(sum(t**(4*i)*s**i for i in range(500)))
    assert orbit_nonzero(large,-4)['collision_indices_checked']==[1]
    print('PASS sparse Laurent collision checks agree with direct rational arithmetic, including negative exponents, rational coefficients and a large collision',flush=True)


if __name__=='__main__':check()
