"""Compare actual serial_step with independent exact planar TL composition.

The oracle constructs JW projectors, trivalent vertices and elementary
cup/cap/crossing matchings; it does not use recoupling coefficients.
"""
from fractions import Fraction as Q
from functools import lru_cache
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
from sage.all import QQ

ROOT=Path(__file__).resolve().parents[2]
SOURCE=ROOT/'twobridge/symbolic_fusion_runtime/generic.py'
spec=importlib.util.spec_from_file_location('serial_native_generic',SOURCE)
g=importlib.util.module_from_spec(spec);sys.modules[spec.name]=g;spec.loader.exec_module(g)
A=Q(2);DELTA=-(A*A+A**-2)


def pairing(pairs):
    return tuple(sorted(tuple(sorted(p)) for p in pairs))


@lru_cache(None)
def compose_pair(n,k,m,p,q):
    parent=list(range(n+k+m))
    def find(x):
        while parent[x]!=x:
            parent[x]=parent[parent[x]];x=parent[x]
        return x
    def union(a,b):parent[find(a)]=find(b)
    for a,b in q:union(a,b)  # inner: n input + k output
    for a,b in p:union(n+a,n+b)  # outer: k input + m output
    components={}
    for i in range(n+k+m):components.setdefault(find(i),[]).append(i)
    pairs=[];loops=0
    for values in components.values():
        outer=[v if v<n else v-k for v in values if v<n or v>=n+k]
        if not outer:loops+=1
        else:
            assert len(outer)==2
            pairs.append(outer)
    return pairing(pairs),loops


class Map:
    def __init__(self,n,m,terms):
        self.n=n;self.m=m;self.terms={p:c for p,c in terms.items() if c}
    def __add__(self,other):
        assert (self.n,self.m)==(other.n,other.m)
        out=self.terms.copy()
        for p,c in other.terms.items():out[p]=out.get(p,Q(0))+c
        return Map(self.n,self.m,out)
    def scale(self,c):return Map(self.n,self.m,{p:c*v for p,v in self.terms.items()})
    def then(self,outer):
        assert self.m==outer.n
        out={}
        for p,a in outer.terms.items():
            for q,b in self.terms.items():
                r,loops=compose_pair(self.n,self.m,outer.m,p,q)
                out[r]=out.get(r,Q(0))+a*b*DELTA**loops
        return Map(self.n,outer.m,out)
    def right(self,k):
        out={}
        for p,c in self.terms.items():
            remap=lambda x:x if x<self.n else x+k
            out[pairing([(remap(a),remap(b)) for a,b in p]+[(self.n+i,self.n+k+self.m+i) for i in range(k)])]=c
        return Map(self.n+k,self.m+k,out)
    def left(self,k):
        out={}
        for p,c in self.terms.items():
            remap=lambda x:x+k if x<self.n else x+2*k
            out[pairing([(remap(a),remap(b)) for a,b in p]+[(i,k+self.n+i) for i in range(k)])]=c
        return Map(self.n+k,self.m+k,out)
    def dual(self):
        remap=lambda x:self.m+x if x<self.n else x-self.n
        return Map(self.m,self.n,{pairing([(remap(a),remap(b)) for a,b in p]):c for p,c in self.terms.items()})
    def __eq__(self,o):return (self.n,self.m,self.terms)==(o.n,o.m,o.terms)


@lru_cache(None)
def identity(n):return Map(n,n,{pairing((i,n+i) for i in range(n)):Q(1)})


@lru_cache(None)
def cup(n,p):
    return Map(n,n+2,{pairing([(i,n+i+(2 if i>=p else 0)) for i in range(n)]+[(n+p,n+p+1)]):Q(1)})


def cap(n,p):return cup(n,p).dual()


@lru_cache(None)
def generator(n,i):return cap(n-2,i-1).then(cup(n-2,i-1))


@lru_cache(None)
def delta(n):
    if n==0:return Q(1)
    if n==1:return DELTA
    return DELTA*delta(n-1)-delta(n-2)


@lru_cache(None)
def jw(n):
    if n<=1:return identity(n)
    lower=jw(n-1).right(1)
    return lower+lower.then(generator(n,n-1)).then(lower).scale(-delta(n-2)/delta(n-1))


@lru_cache(None)
def vertex(a,b,z):
    assert a+b>=z and a+z>=b and b+z>=a and (a+b+z)%2==0
    m=(a+b-z)//2;p=a-m
    out=jw(z)
    for j in range(m):out=out.then(cup(z+2*j,p+j))
    return out.then(jw(a).right(b)).then(jw(b).left(a))


@lru_cache(None)
def cross(n,p,a,b,positive):
    parameter=A if positive else 1/A
    def elementary(i):return identity(n).scale(parameter)+generator(n,i).scale(1/parameter)
    def sweep(k):
        out=identity(n)
        for j in range(b):out=out.then(elementary(k+j+1))
        return out
    out=identity(n)
    # Xab(a+1,b)=Xab(a,b) after sOver(p+a,b).
    for j in reversed(range(a)):out=out.then(sweep(p+j))
    return out


def tree(colors,state,root):
    if not colors:
        assert root==0 and not state
        return identity(0)
    out=jw(colors[0]);previous=colors[0]
    assert len(state)==len(colors)-1
    for c,z in zip(colors[1:],state):
        out=vertex(previous,c,z).then(out.right(c));previous=z
    assert previous==root
    return out


def value(x):
    result=QQ(x.numerator()(QQ(2),QQ(1),QQ(1)))/QQ(x.denominator()(QQ(2),QQ(1),QQ(1)))
    return Q(int(result.numerator()),int(result.denominator()))


def denote(colors,values,root):
    out=Map(root,sum(colors),{})
    for state,weight in values.items():out=out+tree(colors,tuple(int(c.constant()) for c in state),root).scale(value(weight))
    return out


def states(colors):
    if not colors:return [((),0)]
    out=[((),colors[0])]
    for c in colors[1:]:out=[(s+(z,),z) for s,p in out for z in range(abs(p-c),p+c+1,2)]
    return out


checks=[]
for colors in [(),(1,1),(2,1,1),(1,2,1),(2,1,2),(1,1,2,1),(2,1,1,1,1)]:
    all_states=states(colors)
    for root in sorted({r for _,r in all_states}):
        raw=[s for s,r in all_states if r==root]
        values={tuple(map(g.label,s)):g.F((-1)**i*(i+1)) for i,s in enumerate(raw)}
        before=denote(colors,values,root)
        events=[('cup',p) for p in range(len(colors)+1)]
        events += [('crossing',k,sign) for k in range(1,len(colors)) for sign in (-1,1)]
        events += [('cap',p) for p in range(len(colors)-1) if colors[p:p+2]==(1,1)]
        for event in events:
            updated,weights=g.serial_step(tuple(map(g.label,colors)),values,event)
            updated=tuple(int(c.constant()) for c in updated)
            kind,p,*rest=event
            if kind=='cup':native=cup(sum(colors),sum(colors[:p]))
            elif kind=='cap':native=cap(sum(colors)-2,sum(colors[:p]))
            else:native=cross(sum(colors),sum(colors[:p-1]),colors[p-1],colors[p],rest[0]==1)
            actual=denote(updated,weights,root)
            expected=before.then(native)
            assert actual==expected,(colors,root,event,actual.terms,expected.terms)
            checks.append({'colors':colors,'root':root,'event':event,'source_states':len(raw),'output_states':len(weights)})
# Exercise reopening after complete closure, including repeated empty boundaries.
colors=(); values={():g.F(1)}; root=0
for event in [('cup',0),('cup',0),('cap',0),('cap',0),('cup',0)]:
    before=denote(colors,values,root)
    updated,weights=g.serial_step(tuple(map(g.label,colors)),values,event)
    updated=tuple(int(c.constant()) for c in updated)
    native=cup(sum(colors),0) if event[0]=='cup' else cap(sum(colors)-2,0)
    assert denote(updated,weights,root)==before.then(native),(colors,event)
    checks.append({'colors':colors,'root':root,'event':event,'source_states':len(values),
                   'output_states':len(weights),'sequence':'close-and-reopen-empty-boundary'})
    colors,values=updated,weights
record={'status':'passed','checks':len(checks),'cases':checks,'oracle':'Independent exact rational planar matchings, JW recursion and native trivalent vertices at A=2; no recoupling formulas in oracle.',
        'sources':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in [SOURCE,Path(__file__).resolve()]},
        'scope':'Finite source correspondence evidence, not a universal proof of Python execution or affine specialization.'}
(ROOT/'lean/validation/skeinuv-serial-native-sage-2026-10-20.json').write_text(json.dumps(record,indent=2)+'\n')
print('SERIAL_NATIVE_PASS',len(checks),'sparse states/maps comparisons')
