"""Read canonical rational-coefficient polynomial terms without repeated addition."""
import re,random,inspect,textwrap,hashlib

def parse_polynomial(B,value):
    if not isinstance(value,str):return B(value)
    names=B.variable_names()
    if names!=('t','s'):return B(value)
    text=value.replace(' ','')
    if not text or not re.fullmatch(r'[0-9ts^*/+\-]+',text) or '^-' in text:return B(value)
    terms=re.findall(r'[+-]?[^+-]+',text)
    if ''.join(terms)!=text:return B(value)
    data={}
    for term in terms:
        sign=-1 if term.startswith('-') else 1;term=term.lstrip('+-');powers=[0,0];coefficient=B.base_ring()(sign)
        for factor in term.split('*'):
            match=re.fullmatch(r'([ts])(?:\^(\d+))?',factor)
            if match:powers[names.index(match[1])]+=int(match[2] or 1)
            elif re.fullmatch(r'\d+(?:/\d+)?',factor):coefficient*=B.base_ring()(factor)
            else:return B(value)
        key=tuple(powers);data[key]=data.get(key,0)+coefficient
    return B(data)

def verify(B):
    rng=random.Random(620016);t,s=B.gens()
    for _ in range(100):
        p=sum((B.base_ring()(rng.randrange(-50,51))/rng.randrange(1,10)*t**rng.randrange(14)*s**rng.randrange(9) for j in range(20)),B(0))
        if parse_polynomial(B,str(p))!=p:raise ValueError('polynomial parse mismatch')
    for value in ['0','1','-t','1/2*t^2 - 3/7*s','(t+s)^2']:
        if parse_polynomial(B,value)!=B(value):raise ValueError('special parse mismatch')
    return 105

def orbit_replay_replacement(original):
    source=textwrap.dedent(inspect.getsource(original))
    old="vector(S.B,r['row'])";new="vector(S.B,[parse_polynomial(S.B,c) for c in r['row']])"
    if source.count(old)!=1:raise ValueError('unexpected orbit replay source')
    namespace=dict(original.__globals__,parse_polynomial=parse_polynomial)
    exec(source.replace(old,new),namespace)
    return namespace[original.__name__],{'original_sha256':hashlib.sha256(source.encode()).hexdigest(),'old_expression':old,'new_expression':new}
