"""Symbolic-q modular Ore division and coefficientwise CRT/Wang lifting.

Coefficients live in F_p(q,x), sigma(q)=q, sigma(x)=q*x. No parameter
evaluation is used. Reconstruction is a candidate until an exact product
identity (including the remainder) passes. Serialized fractions are monic
in the denominator's leading coefficient and retain both indeterminates.
"""
import base64,json,zlib
from parallel_backend import ordered_map
from math import gcd,isqrt
from sage.all import QQ,PolynomialRing


def parse_integer_polynomial(expression,ring):
    """Bulk parse expanded q,x polynomials; never eval generated text."""
    expression=expression.strip()
    if expression.startswith('(') and expression.endswith(')'):expression=expression[1:-1]
    terms={}
    for term in expression.replace(' - ',' + -').split(' + '):
        term=term.strip();coefficient=-1 if term.startswith('-') else 1
        if term.startswith(('-', '+')):term=term[1:]
        exponents=[0,0]
        for factor in term.split('*'):
            if factor[:1] in ('q','x'):
                name=factor[0]
                if factor!=name and not factor.startswith(name+'^'):
                    raise ValueError('unsupported polynomial factor')
                power=1 if factor==name else int(factor[2:])
                if power<0:raise ValueError('negative polynomial exponent')
                exponents[name=='x']+=power
            else:coefficient*=int(factor)
        mon=tuple(exponents);terms[mon]=terms.get(mon,0)+coefficient
    return ring(terms)


def parse_integer_fraction(expression,field):
    """Read the canonical integer-polynomial fractions in the generic store."""
    if expression.count(')/(')==1 and expression.startswith('(') and expression.endswith(')'):
        num,den=expression[1:-1].split(')/(')
    elif '/' not in expression:num,den=expression,'1'
    else:raise ValueError('expected an expanded integer-polynomial fraction')
    numerator=parse_integer_polynomial(num,field.ring())
    denominator=parse_integer_polynomial(den,field.ring())
    if not denominator:raise ValueError('exceptional prime: denominator reduced to zero')
    return field(numerator)/field(denominator)


def pack(value):
    raw=json.dumps(value,separators=(',',':')).encode()
    return {'encoding':'zlib-json-base64-v1','payload':base64.b64encode(zlib.compress(raw,6)).decode()}


def unpack(value):
    if value['encoding']!='zlib-json-base64-v1':raise ValueError('unknown encoding')
    return json.loads(zlib.decompress(base64.b64decode(value['payload'])))


def encode(c):
    # Canonical polynomial representatives are essential for coefficient CRT.
    # Fail loudly if the backend cannot reduce, rather than serializing a/a.
    c.reduce()
    numerator,denominator=c.numerator(),c.denominator()
    scale=denominator.leading_coefficient();numerator/=scale;denominator/=scale
    return [[[int(i),int(j),int(v)] for (i,j),v in sorted(p.dict().items())]
            for p in (numerator,denominator)]


def decode(record,field):
    ring=field.ring()
    return field(ring({(i,j):v for i,j,v in record[0]}))/field(ring({(i,j):v for i,j,v in record[1]}))


def shift(c,j):
    """Apply sigma^j by reindexing monomials, avoiding Singular substitution.

    (i,b) maps to (i+j*b,b). A common q-power clears negative exponents;
    the input fraction is reduced and this Laurent automorphism preserves
    coprimality up to that q-power, so no new polynomial gcd is needed.
    """
    if not c or not j:return c
    ring=c.parent().ring();parts=[c.numerator().dict(),c.denominator().dict()]
    lower=min(i+j*b for part in parts for i,b in part)
    polys=[ring({(i+j*b-lower,b):v for (i,b),v in part.items()}) for part in parts]
    return type(c)(c.parent(),polys[0],polys[1],coerce=False,reduce=False)


def product(a,b):
    field=a[0].parent()
    def coefficient(k):
        return str(sum((a[i]*shift(b[k-i],i) for i in range(len(a))
                       if 0 <= k-i < len(b) and a[i] and b[k-i]),field(0)))
    return list(map(field,ordered_map('ore-products',coefficient,range(len(a)+len(b)-1))))


def divide(a,b,load=None,save=None,progress=None):
    field=a[0].parent();remainder=list(a);quotient=[field(0)]*max(0,len(a)-len(b)+1)
    start=len(quotient)-1
    if load is not None:
        old=load()
        if old is not None:
            start=old['next'];remainder=[decode(c,field) for c in old['remainder']]
            quotient=[decode(c,field) for c in old['quotient']]
    for i in range(start,-1,-1):
        coefficient=remainder[i+len(b)-1]/shift(b[-1],i);quotient[i]=coefficient
        def update(j): return str(remainder[i+j]-coefficient*shift(b[j],i))
        updated = ordered_map('ore-updates',update,range(len(b)))
        remainder[i:i+len(b)] = list(map(field,updated))
        if remainder[i+len(b)-1]:raise ValueError('Ore leading term failed to cancel')
        remainder.pop()
        if save:save(i,{'next':i-1,'quotient':list(map(encode,quotient)),
                        'remainder':list(map(encode,remainder))})
        if progress:progress(i,coefficient)
    return quotient,remainder


def ratrec(residue,modulus):
    """Wang EEA with the essential invertible-denominator check."""
    bound=isqrt(modulus//2);r0,r1=modulus,residue%modulus;t0,t1=0,1
    while r1>bound:
        z=r0//r1;r0,r1=r1,r0-z*r1;t0,t1=t1,t0-z*t1
    if not t1 or abs(t1)>bound or gcd(t1,modulus)!=1:return None
    return (-r1,-t1) if t1<0 else (r1,t1)


def lift_fraction(images,primes):
    """CRT normalized polynomial representatives. Success is only a candidate."""
    if len(images)!=len(primes) or len(set(primes))!=len(primes):raise ValueError('invalid CRT images')
    # An extra modular gcd or leading-support drop changes normalization.
    leading=[max((i+j,-j,i,j) for i,j,c in image[1] if c) for image in images]
    if len(set(leading))!=1:raise ValueError('exceptional denominator leading profile')
    result=[];modulus=None
    for part in range(2):
        rows=[{(i,j):v for i,j,v in image[part]} for image in images];values={};M=1
        for p,row in zip(primes,rows):
            inverse=pow(M,-1,p)
            values={m:values.get(m,0)+M*((row.get(m,0)-values.get(m,0))*inverse%p)
                    for m in set(values)|set(row)}
            M*=p
        lifted=[]
        for (i,j),v in sorted(values.items()):
            fraction=ratrec(v,M)
            if fraction is None:return None
            if fraction[0]:lifted.append([i,j,*fraction])
        result.append(lifted);modulus=M
    return {'coefficients':result,'modulus':str(modulus),'candidate_only':True}


def decode_qq(record,field):
    polys=[field.ring()({(i,j):QQ(a)/b for i,j,a,b in part}) for part in record['coefficients']]
    return field(polys[0])/field(polys[1])
