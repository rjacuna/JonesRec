"""Fresh symbolic-in-A fusion contraction, returning every core moment at once."""
import sys,time,json,os,resource
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'twobridge'))
from sage.all import PolynomialRing
from mixed_fusion_tree import KL
from fusion_bilinear import norm,step
from fusion_block_loop import apply_loop

def evaluate(task):
 side,a,b,design,directory=task;started=time.perf_counter()
 events=design['diagram']['instructions'];cut=next(i for i,e in enumerate(events) if e[0]=='block_loop')
 def contract(es,reverse):
  colors=(a,a);values={(2*b,):KL.R(1)};peak=1
  for event in es:
   colors,values=step(colors,values,event,reverse=reverse);peak=max(peak,len(values))
  return colors,values,peak
 colors,left,p=contract(events[:cut],False)
 right_colors,right,q=contract(list(reversed(events[cut+1:])),True)
 assert colors==right_colors
 P=PolynomialRing(KL.R,'w');w=P.gen()
 inserted=apply_loop(colors,{s:P(c) for s,c in left.items()},*events[cut][1:],weight=lambda d:w**d)
 polynomial=sum((c*right.get(s,0)*norm(colors,s) for s,c in inserted.items()),P(0))
 polynomial=P(polynomial/norm((a,a),(2*b,))*(-KL.A**3)**design['framing'])
 row={'side':side,'a':a,'b':b,'channels':[[int(k),str(v)] for k,v in polynomial.dict().items()],
      'seconds':time.perf_counter()-started,'peak_fusion_states':max(p,q,len(inserted)),
      'peak_worker_rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
 target=Path(directory)/f'{side}_{a}_{b}.json'
 with target.open('x') as f:json.dump(row,f);f.flush();os.fsync(f.fileno())
 return {k:v for k,v in row.items() if k!='channels'}
