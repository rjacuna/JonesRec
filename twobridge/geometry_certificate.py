"""Exact separation certificate for the horizontal generic projection perturbation.

This certifies an embedding isotopy in the complement of the two removed
vertical strands. It does not identify the input polygon with a particular
peripheral curve or calibrate its framing.
"""
from fractions import Fraction as F

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def d2(a,b,c,d):
 u,v,w=sub(b,a),sub(d,c),sub(a,c)
 aa,bb,cc,dd,ee=dot(u,u),dot(u,v),dot(v,v),dot(u,w),dot(v,w)
 assert aa and cc
 clamp=lambda x:max(F(0),min(F(1),x))
 pairs=[(s,clamp((ee+bb*s)/cc)) for s in (F(0),F(1))]+[(clamp((bb*t-dd)/aa),t) for t in (F(0),F(1))]
 det=aa*cc-bb*bb
 if det:
  s=(bb*ee-cc*dd)/det;t=(aa*ee-bb*dd)/det
  if 0<=s<=1 and 0<=t<=1:pairs.append((s,t))
 return min(sum((w[i]+s*u[i]-t*v[i])**2 for i in range(3)) for s,t in pairs)
def certify_polygon(points,eps=F(1,10**11),verbose=False):
 # Every vertex moves by at most sqrt(2)*102*eps. Twice that displacement
 # bounds the change of distance between two linearly moving segments.
 threshold2=8*(102*eps)**2
 segs=list(zip(points,points[1:]+points[:1]));n=len(segs);minimum=None
 obstacles=[((F(x),F(1),F(0)),(F(x),F(1),F(1))) for x in (1,5)]
 pairs=[(a,b,c,d) for i,(a,b) in enumerate(segs) for j,(c,d) in enumerate(segs[:i]) if i!=j+1 and not(i==n-1 and j==0)]
 pairs +=[(a,b,c,d) for a,b in segs for c,d in obstacles]
 tested=0
 for a,b,c,d in pairs:
  lower=sum(max(F(0),min(a[k],b[k])-max(c[k],d[k]),min(c[k],d[k])-max(a[k],b[k]))**2 for k in range(3))
  if lower>threshold2:continue
  distance=d2(a,b,c,d);tested+=1
  assert distance>threshold2,('embedding perturbation not certified',distance,threshold2,a,b,c,d)
  minimum=distance if minimum is None else min(minimum,distance)
 # Adjacent segments must remain nondegenerate and cannot overlap during
 # the straight-line vertex perturbation.
 E=408*eps
 for i,p in enumerate(points):
  u=sub(points[i-1],p);v=sub(points[(i+1)%n],p)
  assert dot(u,u)>E*E and dot(v,v)>E*E
  error=E*(sum(abs(x) for x in u)+sum(abs(x) for x in v))+E*E
  cross=(u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0])
  assert dot(u,v)<-error or dot(cross,cross)>error*error
 if verbose:print('PASS polygon perturbation certificate',n,'close pairs',tested,flush=True)
 return {'vertices':n,'close_pairs_checked':tested,'perturbation':str(eps),'certified':True}
