"""Exact first Taylor jet of a punctured-disk bracket at t=-1.

Write P(t)=P0+(t+1)P1 modulo (t+1)^2, with xprime=x. Mirroring
all crossings replaces t by t^-1 while fixing the three zero-framed basis
loops. Thus P1 is the sum, over crossings, of the classical B-smoothing
minus the classical A-smoothing. Classical values are products of minus
SL2 traces of free-group words. Disjoint left/right cuts retain those
nonabelian words; winding totals alone would not suffice.

The trace recursion uses Cayley-Hamilton for tr(A)=tr(B)=-x,
tr(AB)=-y. It evaluates the supplied diagram's framing, without silently
converting to a peripheral surface framing.
"""
import time
from functools import lru_cache
from sage.all import QQ,PolynomialRing
import graph_bracket as G
from basis_geometry import basis
from le_geometry import as_curve

R=PolynomialRing(QQ,names=('x','y'));x,y=R.gens()
def wadd(a,b):
 out=list(a)
 for c in b:
  if out and out[-1]==-c:out.pop()
  else:out.append(c)
 return tuple(out)
def winverse(w):return tuple(-a for a in w[::-1])
def cutword(a,b):
 if not(a[1]<=1<b[1] or b[1]<=1<a[1]):return ()
 X=a[0]+(1-a[1])*(b[0]-a[0])/(b[1]-a[1]);sign=1 if b[1]>a[1] else -1
 if X<1:return(-sign,)
 if X>5:return(2*sign,)
 return ()
def from_curves(curves):
 return G.from_curves(curves,winding=cutword,combine=wadd,inverse=winverse,zero=())
def reconnect(edges,verts,pairs):
 return G.reconnect(edges,verts,pairs,combine=wadd,inverse=winverse,zero=())
@lru_cache(None)
def trace(word):
 word=list(word)
 while len(word)>1 and word[0]==-word[-1]:word=word[1:-1]
 a,b,c,d=R(1),R(0),R(0),R(0)
 for letter in word:
  if abs(letter)==1:aa,bb,cc,dd=-b-(y+x*x)*c+x*d,a-x*b-x*c-y*d,-x*c+d,-c
  else:aa,bb,cc,dd=-c,-d,a-x*c,b-x*d
  if letter<0:aa,bb,cc,dd=-x*a-aa,-x*b-bb,-x*c-cc,-x*d-dd
  a,b,c,d=aa,bb,cc,dd
 return 2*a-x*(b+c)-y*d

def classical(edges,loops=()):
 result=R(1)
 for word in loops:result*=-trace(word)
 seen=set()
 for h in edges:
  if h in seen:continue
  cur=h;word=()
  while cur not in seen:
   seen.add(cur);seen.add((cur[0],(cur[1]+2)%4))
   dest,w=edges[cur];word=wadd(word,w);cur=(dest[0],(dest[1]+2)%4)
  result*=-trace(word)
 return result

def jet(curves,verbose=False):
 st=time.time();edges,loops=from_curves(curves);p=classical(edges,loops);derivative=R(0)
 for v in sorted(set(v for v,h in edges)):
  for sign,pair in [(-1,[(0,1),(2,3)]),(1,[(0,3),(1,2)])]:
   e,ll=reconnect(edges,{v},[((v,a),(v,b)) for a,b in pair])
   derivative+=sign*classical(e,loops+ll)
  if verbose and v%50==0:print('jet',v,'of',len(edges)//4,'seconds',time.time()-st,flush=True)
 return p,derivative


def product_jet(curve, k):
    """Evaluate the bracket jet with k independently placed basis loops."""
    return jet([as_curve(curve)] + basis(k))
