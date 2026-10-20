"""Exact symbolic check of the recoupling metric; no color specialization."""
import json,time
from pathlib import Path
from generic import aa,label,ZERO,recouple,theta,delta,Rat,F
from sage.all import matrix
start=time.perf_counter();one=label(1)
old=(aa-1,aa+1);new=(ZERO,label(2))
def norm(a,b,i,c,d):
 return Rat().mul(theta(a,b,i)).mul(theta(i,c,d)).mul(delta(i),-1).mul(delta(d),-1).value()
change=matrix(F,[[recouple(aa,one,i,one,aa,j) for i in old] for j in new])
gold=matrix.diagonal(F,[norm(aa,one,i,one,aa) for i in old])
gnew=matrix.diagonal(F,[norm(one,one,j,aa,aa) for j in new])
assert change.transpose()*gnew*change==gold
result={'symbolic_recoupling_metric_identity':True,'color_specializations':0,'seconds':time.perf_counter()-start}
with (Path(__file__).resolve().parent/'orthogonality_check.json').open('x') as f:json.dump(result,f,indent=2)
print(json.dumps(result))
