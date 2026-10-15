"""Existing symbolic-parameter CRT solver, with equivalent fast polynomial I/O."""
import argparse,hashlib,inspect,json,re,sys,textwrap,random
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
from sage.all import QQ,GF,PolynomialRing
from skein_store import Store,digest
from exact_division import exact_quotient
import annihilation_orbit_crt as original
PARENT='2cc10c902929fd5f7dcb1e739d97c6aa238dc14fe983a24083c28b20ab0faf6c'

def parse(B,value):
    if not isinstance(value,str):return B(value)
    names=B.variable_names();text=value.replace(' ','')
    if len(names)!=2 or any(len(n)!=1 for n in names) or '^-' in text:return B(value)
    terms=re.findall(r'[+-]?[^+-]+',text)
    if ''.join(terms)!=text:return B(value)
    data={}
    for term in terms:
        coefficient=B.base_ring()(-1 if term.startswith('-') else 1);powers=[0,0]
        for f in term.lstrip('+-').split('*'):
            m=re.fullmatch('(['+''.join(names)+r'])(?:\^(\d+))?',f)
            if m:powers[names.index(m[1])]+=int(m[2] or 1)
            elif re.fullmatch(r'\d+(?:/\d+)?',f):coefficient*=B.base_ring()(QQ(f))
            else:return B(value)
        key=tuple(powers);data[key]=data.get(key,0)+coefficient
    return B(data)

def adapt(fn,replacements,extra=None):
    source=textwrap.dedent(inspect.getsource(fn))
    for old,new in replacements:
        if source.count(old)!=1:raise ValueError('unexpected solver source: '+old)
        source=source.replace(old,new)
    namespace=dict(fn.__globals__,parse=parse,exact_quotient=exact_quotient,**(extra or {}))
    exec(source,namespace);return namespace[fn.__name__]

prepare=adapt(original.prepare,[
    ("row=list(map(B,saved_row['row']))","row=[parse(B,c) for c in saved_row['row']]"),
    ("B(c).dict()","parse(B,c).dict()"),
    ("str(c//content)","str(exact_quotient(c,content))")])
worker=adapt(original.worker,[("rows=[vector(B,row) for row in data['rows']]","rows=[vector(B,[parse(B,c) for c in row]) for row in data['rows']]")],{'prepare':prepare})
reconstruct=adapt(original.reconstruct,[
    ("rows=[vector(C,row) for row in data['rows']]","rows=[vector(C,[parse(C,c) for c in row]) for row in data['rows']]"),
    ("original_rows=[vector(B,row['row']) for row in saved]","original_rows=[vector(B,[parse(B,c) for c in row['row']]) for row in saved]")])

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--prime',type=int);ap.add_argument('--tasks',nargs='*');args=ap.parse_args()
    store=Store(ROOT/'out/certification_62_20261015/family.sqlite')
    rng=random.Random(620023)
    for domain in [QQ,GF(536870909)]:
        B=PolynomialRing(domain,names=('u','s'));u,s=B.gens()
        for _ in range(40):
            p=sum((domain(rng.randrange(-20,21))*u**rng.randrange(8)*s**rng.randrange(7) for j in range(15)),B(0))
            if parse(B,str(p))!=p:raise ValueError('modular parser regression failed')
    proof={'source':Path(__file__).read_text(),'sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
           'scope':'Only polynomial parsing and exact quotient evaluation are substituted; finite-field parameters remain symbolic and final reconstruction checks every original rational coordinate.'}
    store.put(PARENT,'modular_codec',digest(proof),proof)
    if args.prime:
        task=worker(PARENT,23,args.prime,store=store);print('MODULAR_RESULT',task,flush=True)
    elif args.tasks:
        result=reconstruct(args.tasks,store=store)
        if result is None:print('MORE_PRIMES_REQUIRED',flush=True)
        else:
            store.put(PARENT,'left_multiple',0,result['left_multiplier'])
            print('EXACT_LEFT_MULTIPLE_SAVED',result['left_multiplier_order'],flush=True)
    else:ap.error('provide --prime or --tasks')

if __name__=='__main__':main()
