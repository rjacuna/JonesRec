"""Exact polynomial quotients without Singular's quadratic monomial division path."""
import inspect,textwrap,hashlib,random

def exact_quotient(p,d):
    B=p.parent();terms=d.dict()
    if not terms:raise ZeroDivisionError
    if len(terms)==1:
        powers,coefficient=next(iter(terms.items()))
        if tuple(powers)==(0,)*B.ngens() and coefficient==1:return p
        result={}
        for monomial,c in p.dict().items():
            shifted=tuple(a-b for a,b in zip(monomial,powers))
            if min(shifted)<0:raise ArithmeticError('nonexact monomial division')
            result[shifted]=c/coefficient
        return B(result)
    q,r=p.quo_rem(d)
    if r:raise ArithmeticError('nonexact polynomial division')
    return q

def replacement(original):
    source=textwrap.dedent(inspect.getsource(original))
    old='[c//content for c in p]';new='[exact_quotient(c,content) for c in p]'
    if source.count(old)!=1:raise ValueError('unexpected normalization source')
    namespace=dict(original.__globals__,exact_quotient=exact_quotient)
    exec(source.replace(old,new),namespace)
    return namespace[original.__name__],{'original_sha256':hashlib.sha256(source.encode()).hexdigest(),
                                       'old_expression':old,'new_expression':new}

def verify(B):
    rng=random.Random(6262);t,s=B.gens()
    divisors=[B(1),B(-1),B(7),t**9*s**4,3*t**2*s,t+s+1,(t-s)*(s+2)]
    tests=0
    for d in divisors:
        for _ in range(12):
            q=sum((rng.randrange(-20,21)*t**rng.randrange(9)*s**rng.randrange(7) for j in range(15)),B(0))
            p=d*q;found=exact_quotient(p,d)
            if found!=q or found!=p//d:raise ValueError('quotient mismatch')
            tests+=1
    return tests
