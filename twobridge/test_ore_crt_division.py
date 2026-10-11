"""Meaningful checks of symbolic-q division, resumability and CRT lifting."""
from sage.all import QQ,GF,PolynomialRing
from ore_crt_division import (parse_integer_fraction,product,divide,pack,unpack,
                              encode,lift_fraction,decode_qq,ratrec,shift)


def run():
    field=PolynomialRing(QQ,names=('q','x')).fraction_field();q,x=map(field,field.ring().gens())
    value=(17*q**3*x**2-q*x+3)/(q**2+x+1)
    for j in [-7,-1,0,1,16]:
        for f in [value,(q+x)/(q**2+x**2+1),q/x,x/q,field(0)]:
            assert shift(f,j)==f(q=q,x=q**j*x)
            assert shift(shift(f,j),-j)==f
    assert parse_integer_fraction(str(value),field)==value
    for bad in ('__import__("os")','q^(-1)','q**2','1/(q-q)'):
        try:parse_integer_fraction(bad,field)
        except (ValueError,TypeError):pass
        else:raise AssertionError('unsafe or unsupported syntax accepted')
    A=[x+1,field(1)];R=[q*x,1/(x+q),field(1)];P=product(R,A)
    assert product(R,A)!=product(A,R)
    expected,rem=divide(P,A);assert expected==R and not any(rem)
    interrupted=[]
    def save(i,state):
        interrupted.append(unpack(pack(state)))
        raise InterruptedError('complete layer saved')
    try:divide(P,A,save=save)
    except InterruptedError:pass
    else:raise AssertionError('interruption missing')
    resumed,rem=divide(P,A,load=lambda:interrupted[-1]);assert resumed==R and not any(rem)
    corrupted=list(P);corrupted[0]+=1
    recovered,remainder=divide(corrupted,A);assert recovered==R and remainder==[field(1)]
    # Avoid premature homogenization: (E-h)S=c*A converts division of D
    # into division of (E-h)D. This specifically tests a nonzero remainder.
    S=[x+q];h=-shift(S[0],1)*A[0]/S[0]
    D=product(R,A);D[0]+=S[0]
    R0,S0=divide(D,A);assert R0==R and S0==S
    T=product([-h,field(1)],S0);c=T[-1]
    assert T==[c*a for a in A]
    shortcut=product([-h,field(1)],R0);shortcut[0]+=c
    assert product(shortcut,A)==product([-h,field(1)],D)
    monic=[a/shift(D[-1],1) for a in shortcut]
    assert product(monic,A)==[a/shift(D[-1],1) for a in product([-h,field(1)],D)]
    primes=[101,103,107];images=[]
    for p in primes:
        k=PolynomialRing(GF(p),names=('q','x')).fraction_field()
        images.append(encode(parse_integer_fraction(str(value),k)))
    candidate=lift_fraction(images,primes);assert candidate['candidate_only']
    assert decode_qq(candidate,field)==value
    assert ratrec(36,105) is None
    from eight_eleven_symbolic_crt import worker
    try:worker(2147483647)
    except ValueError as error:assert '2^29' in str(error)
    else:raise AssertionError('unsupported modular GCD characteristic accepted')
    for image in images:assert unpack(pack(image))==image
    bad=list(images);bad[1]=[bad[1][0],[[0,3,1]]]
    try:lift_fraction(bad,primes)
    except ValueError:pass
    else:raise AssertionError('incompatible denominator profile accepted')
    print('PASS symbolic-q Ore shifts; complete checkpoint replay; nonzero remainder; CRT/Wang; unsafe parser inputs; exceptional profiles')


if __name__=='__main__':run()
