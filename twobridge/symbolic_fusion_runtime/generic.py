"""Generic-chamber fusion labels and cancellable quantum-factorial ratios.

Labels are affine in a,b, ordered in the chamber a >> b >> 1. Rational
identities obtained there extend wherever regular. A,u=A^a,v=A^b are formal.
"""
from collections import Counter
from functools import lru_cache
import tuple_indices as TI
from sage.all import QQ,PolynomialRing
P=PolynomialRing(QQ,names=('A','u','v'));F=P.fraction_field();A,u,v=map(F,P.gens())
class L(tuple):
 def __new__(cls,a=0,b=0,c=0):return tuple.__new__(cls,(int(a),int(b),int(c)))
 def __add__(self,other):
  other=label(other);return L(*(x+y for x,y in zip(self,other)))
 __radd__=__add__
 def __neg__(self):return L(*(-x for x in self))
 def __sub__(self,other):return self+-label(other)
 def __rsub__(self,other):return label(other)+-self
 def __floordiv__(self,n):

  if not all(x%n==0 for x in self):raise ValueError((self,n))
  return L(*(x//n for x in self))
 def __abs__(self):return self if self>=ZERO else -self
 def constant(self):
  if self[:2]!=(0,0):raise ValueError('not constant: '+str(self))
  return self[2]
def label(x):return x if isinstance(x,L) else L(0,0,x)
ZERO=L();aa=L(1);bb=L(0,1)
def power(n):
 n=label(n);return u**n[0]*v**n[1]*A**n[2]
def sign(n):
 n=label(n)
 if n[0]%2 or n[1]%2:raise ValueError('uncancelled generic parity '+str(n))
 return F((-1)**n[2])
@lru_cache(None)
def qi(n):return (power(label(n)+label(n))-1/power(label(n)+label(n)))/(A**2-A**-2)
def admissible(a,b,c):
 a,b,c=map(label,(a,b,c));return all(x%2==0 for x in a+b+c) and abs(a-b)<=c<=a+b

def channels(a,b):
 a,b=map(label,(a,b))
 if a[:2]==(0,0):small,big=a.constant(),b
 elif b[:2]==(0,0):small,big=b.constant(),a
 else:raise ValueError('unbounded channel request')
 return [big+k for k in range(-small,small+1,2) if admissible(a,b,big+k)]
def intersect(a,b,c,d):
 try:seq=channels(a,b);other=(c,d)
 except ValueError:seq=channels(c,d);other=(a,b)
 return [e for e in seq if admissible(*other,e)]
class Rat:
 def __init__(self):self.facts=Counter();self.parity=ZERO
 def fact(self,n,e=1):
  n=label(n)
  if n<ZERO:raise ValueError('negative factorial '+str(n))
  self.facts[n]+=e;return self
 def mul(self,other,e=1):
  self.parity=self.parity+(other.parity if e==1 else -other.parity)
  for n,k in other.facts.items():self.facts[n]+=e*k
  return self
 def value(self):
  out=sign(self.parity);groups={}
  for n,e in self.facts.items():
   if e:groups.setdefault(n[:2],[]).append((n[2],e))
  for (a,b),rows in groups.items():
   if (a,b)==(0,0):
    for c,e in rows:
     for k in range(1,c+1):out*=qi(L(0,0,k))**e
   else:
    if sum(e for c,e in rows):raise ValueError('uncancelled generic factorial '+str(((a,b),rows)))
    lo=min(c for c,e in rows)
    for c,e in rows:
     for k in range(lo+1,c+1):out*=qi(L(a,b,k))**e
  return out

def theta(a,b,c):
 if not admissible(a,b,c):raise ValueError((a,b,c))
 m=(a+b-c)//2;n=(b+c-a)//2;p=(a+c-b)//2;r=Rat();r.parity=m+n+p
 for z in (m+n+p+1,m,n,p):r.fact(z)
 for z in (m+n,n+p,m+p):r.fact(z,-1)
 return r
def delta(n):
 r=Rat();r.parity=n;r.fact(n+1).fact(n,-1);return r
def recouple_programs(a,b,i,c,d,j):
 """Return the complete finite Counter programs used by recouple.

 This is also the export boundary for independently checked affine values.
 """
 a,b,i,c,d,j=map(label,(a,b,i,c,d,j))
 if not all(admissible(*tri) for tri in ((a,b,i),(c,d,i),(a,d,j),(b,c,j))):return []
 # KL tet(a,d,i,c,b,j).
 ta,tb,te,tc,td,tf=a,d,i,c,b,j
 low=[(ta+td+te)//2,(tb+tc+te)//2,(ta+tb+tf)//2,(tc+td+tf)//2]
 high=[(tb+td+te+tf)//2,(ta+tc+te+tf)//2,(ta+tb+tc+td)//2]
 lo=max(low);hi=min(high);count=(hi-lo).constant()
 # A constant nonnegative span is finite; no arbitrary upper bound is needed.
 if count<0:raise ValueError((lo,hi))
 programs=[]
 for offset in range(count+1):
  k=lo+offset;r=Rat();r.parity=k
  for h in high:
   for l in low:r.fact(h-l)
  for color in (ta,tb,te,tc,td,tf):r.fact(color,-1)
  r.fact(k+1)
  for l in low:r.fact(k-l,-1)
  for h in high:r.fact(h-k,-1)
  r.mul(delta(j)).mul(theta(a,d,j),-1).mul(theta(b,c,j),-1)
  programs.append(r)
 return programs

@lru_cache(None)
def recouple(a,b,i,c,d,j):
 return sum((r.value() for r in recouple_programs(a,b,i,c,d,j)),F(0))

@lru_cache(None)
def twist(a,b,c,s=1):
 # Squared affine terms cancel to affine for a fundamental crossing.
 def sq(n):
  x,y,z=n;return (x*x,y*y,2*x*y,2*x*z+2*x,2*y*z+2*y,z*z+2*z)
 rows=[sq(z) for z in (c,a,b)];q=tuple(rows[0][k]-rows[1][k]-rows[2][k] for k in range(6))
 if q[:3]!=(0,0,0):raise ValueError(q)
 exponent=L(*q[3:])//2;out=sign((a+b-c)//2)*power(exponent)
 return out if s==1 else 1/out
@lru_cache(None)
def exchange_terms(x,a,b,y,i,j,s):
 return tuple((e,recouple(x,a,i,b,y,e),twist(a,b,e,s),recouple(b,a,e,y,x,j))
              for e in intersect(a,b,x,y))

@lru_cache(None)
def exchange(x,a,b,y,s):
 out={}
 for i in intersect(x,a,b,y):
  for j in intersect(x,b,a,y):
   value=sum(f*r*g for e,f,r,g in exchange_terms(x,a,b,y,i,j,s))
   if value:out[i,j]=value
 return out

def serial_step(colors,values,event,reverse=False,observer=None):
 kind,args=TI.event_layout(colors,event,reverse)
 out={}
 def add(s,c):
  old=out.get(s);out[s]=c if old is None else old+c
 if kind=='crossing':
  k,s=args;a,b=colors[k-1:k+1]
  for state,value in values.items():
   old,x,y=TI.crossing_context(colors,state,k)
   if k==1:
    co=twist(a,b,old,s);add(state,value*co)
    if observer is not None:observer(state,state,value,[('R',(a,b,old,s),co)])
    continue
   for (i,j),co in exchange(x,a,b,y,s).items():
    if i==old:add(TI.replace(state,k-2,j),value*co)
   if observer is not None:
    for j in intersect(x,b,a,y):
     for e,f,r,g in exchange_terms(x,a,b,y,old,j,s):
      observer(state,TI.replace(state,k-2,j),value,[('F',(x,a,old,b,y,e),f),
          ('R',(a,b,e,s),r),('F',(b,a,e,y,x,j),g)])
 elif kind=='cup':
  p=args[0];one=label(1)
  for state,value in values.items():
   if p==0:
    target=TI.cup_head(colors,state,ZERO);add(target,value)
    if observer is not None:observer(state,target,value,[('identity',(),F(1))])
   else:
    x=TI.previous(colors,state,p)
    for i in channels(x,one):
     target=TI.cup_insert(state,p,i,x);co=recouple(one,one,ZERO,x,x,i)
     add(target,value*co)
     if observer is not None:observer(state,target,value,[('F',(one,one,ZERO,x,x,i),co)])
 elif kind=='cap':
  p=args[0];a=colors[p]
  if a!=colors[p+1]:raise ValueError('cap colors differ')
  for state,value in values.items():
   x,i,y=TI.cap_context(colors,state,p)
   if p==0:
    if i==ZERO:
     target=TI.cap_remove(colors,state,p);co=delta(a).value();add(target,value*co)
     if observer is not None:observer(state,target,value,[('Delta',(a,),co)])
    elif observer is not None:observer(state,None,value,[('cap rejects channel',(i,),F(0))])
   else:
    if y==x:
     target=TI.cap_remove(colors,state,p);f=recouple(x,a,i,a,x,ZERO);d=delta(a).value()
     add(target,value*f*d)
     if observer is not None:observer(state,target,value,[('F',(x,a,i,a,x,ZERO),f),('Delta',(a,),d)])
    elif observer is not None:observer(state,None,value,[('cap requires equal labels',(x,y),F(0))])
 else:raise ValueError(kind)
 colors=TI.next_colors(colors,kind,args[0],label(1))
 return colors,{s:c for s,c in out.items() if c}

def norm_ratio(colors,state):
 TI.check_state(colors,state)
 if not colors:raise ValueError('norm requires a nonempty boundary')
 r=Rat();previous=colors[0]
 for color,total in zip(colors[1:],state):r.mul(theta(previous,color,total)).mul(delta(total),-1);previous=total
 r.mul(theta(aa,aa,bb+bb),-1).mul(delta(bb+bb))
 return r.value()

def cache_stats():
 return {name:globals()[name].cache_info()._asdict() for name in ('qi','recouple','twist','exchange')}
def clear_caches():
 for name in ('exchange','exchange_terms','twist','recouple','qi'):globals()[name].cache_clear()
