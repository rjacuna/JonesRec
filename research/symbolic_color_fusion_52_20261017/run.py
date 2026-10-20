"""Cold symbolic-color fusion calculation. No color evaluations/interpolation."""
import sys,time,json,resource,os
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path[:0]=[str(HERE),str(ROOT/'twobridge')]
import generic as G
from generic import L,label,ZERO,aa,bb,F,A,u,v,Rat,theta,delta
from fractions import Fraction
from punctured_fusion import compile_morse
from le_geometry import peripheral,as_curve
from u_support import writhe
OUT=HERE/'attempt';OUT.mkdir(exist_ok=False);start=time.perf_counter();peak=0

def dump(name,obj):
 with (OUT/name).open('x') as f:json.dump(obj,f,sort_keys=True);f.flush();os.fsync(f.fileno())
def log(**data):print(json.dumps(dict(data,elapsed=time.perf_counter()-start)),flush=True)
def contract(events,reverse,side,half):
 global peak
 colors=(aa,aa);states={(bb+bb,):F(1)}
 for n,event in enumerate(events):
  colors,states=G.step(colors,states,event,reverse);peak=max(peak,len(states))
  if n%5==0:log(side=side,half=half,event=n+1,total=len(events),states=len(states))
 return colors,states

def transition(group,u,colors,total,stage):
 a,b,c,d=colors;out={}
 for (i,j,k),value in group.items():
  if stage==0:changes=((e,j,k,G.recouple(u,a,i,b,j,e)) for e in G.intersect(a,b,u,j))
  elif stage==1:changes=((i,e,k,G.recouple(u,i,j,c,k,e)) for e in G.intersect(i,c,u,k))
  else:changes=((i,j,e,G.recouple(u,j,k,d,total,e)) for e in G.intersect(j,d,u,total))
  for x,y,z,co in changes:
   if co:out[x,y,z]=out.get((x,y,z),F(0))+value*co
 return {s:c for s,c in out.items() if c}
def fuse(colors,states,p):
 global peak
 groups={}
 for state,value in states.items():groups.setdefault((state[:p-1],state[p+2:]),{})[state[p-1:p+2]]=value
 out={}
 for (prefix,suffix),group in groups.items():
  u=prefix[-1] if prefix else colors[0];total=suffix[0]
  for stage in range(3):
   group=transition(group,u,colors[p:p+4],total,stage);peak=max(peak,len(group))
  for local,value in group.items():out[prefix+local+suffix]=value
 peak=max(peak,len(out))
 return out

def fused_norm(colors,state,p):
 r=Rat();previous=colors[0]
 for color,total in zip(colors[1:p],state[:p-1]):r.mul(theta(previous,color,total)).mul(delta(total),-1);previous=total
 i,j,k=state[p-1:p+2];a,b,c,d=colors[p:p+4]
 for x,y,z in ((a,b,i),(i,c,j),(j,d,k),(previous,k,state[p+2])):r.mul(theta(x,y,z)).mul(delta(z),-1)
 previous=state[p+2]
 for color,total in zip(colors[p+4:],state[p+3:]):r.mul(theta(previous,color,total)).mul(delta(total),-1);previous=total
 r.mul(theta(aa,aa,bb+bb),-1).mul(delta(bb+bb))
 return r.value()

try:
 results={}
 for slope,side in enumerate(('U','V')):
  curve=peripheral(7,5,slope)[0];diagram=compile_morse([curve],horizontal_shear=Fraction(10),loop_slice=Fraction(1,2))
  events=diagram['instructions'];cut=next(i for i,e in enumerate(events) if e[0]=='block_loop');p,n=events[cut][1:];assert n==4
  colors,left=contract(events[:cut],False,side,'left');rc,right=contract(list(reversed(events[cut+1:])),True,side,'right');assert colors==rc
  log(side=side,phase='fuse_left',states=len(left));left=fuse(colors,left,p)
  log(side=side,phase='fuse_right',states=len(right));right=fuse(colors,right,p)
  weights={}
  for state,value in left.items():
   if state in right:
    d=state[p+1];weights[d]=weights.get(d,F(0))+value*right[state]*fused_norm(colors,state,p)
  framing=writhe(as_curve(curve))-diagram['writhes'][0]
  weights={d:c*(-A**3)**framing for d,c in weights.items() if c}
  dump(side+'_weights.json',[[list(d),str(c)] for d,c in weights.items()]);log(side=side,phase='weights',channels=len(weights))
  moments=[]
  for j in range(5):
   moment=sum(c*(-G.power(d+d+2)-1/G.power(d+d+2))**j for d,c in weights.items());moments.append(moment);log(side=side,moment=j)
  results[side]=moments;dump(side+'_moments.json',[str(c) for c in moments])
 dump('result.json',{'complete':True,'seconds':time.perf_counter()-start,'peak_fusion_states':peak,'peak_rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'boundary_color_evaluations':0,'interpolation':False})
except Exception as error:
 dump('failure.json',{'complete':False,'seconds':time.perf_counter()-start,'error':repr(error),'peak_fusion_states':peak,'peak_rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss});raise
