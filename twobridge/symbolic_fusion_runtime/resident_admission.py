"""Completion-gated hysteresis for warm, fixed-owner actors."""
from dataclasses import dataclass,replace
from pathlib import Path
import sys
try:
 from column_policy import memory_thresholds
except ImportError:
 sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'deployment/aws_sage'))
 from column_policy import memory_thresholds

GIB=2**30
@dataclass(frozen=True)
class ResidentAdmission:
 maximum:int
 reserve:int
 limit:int=0
 estimate:int=768*2**20
 completed:frozenset=frozenset()
 blocked_generation:int=0
 last_growth:float=-1e30
 last_sample:float=0
 last_used:int=0
 cooldown:float=15

 def finished(self,token,extra=0):
  return replace(self,completed=self.completed|({token} if token is not None else set()),estimate=max(self.estimate,int(extra)))

 def update(self,available,memory_limit,now):
  if self.maximum<1 or self.reserve<0:raise ValueError('invalid actor admission')
  used=memory_limit-available;current=self.limit or max(1,min(self.maximum,(available-self.reserve)//self.estimate))
  soft,forecast=memory_thresholds(current,memory_limit)
  growth=max(0,(used-self.last_used)/(now-self.last_sample)) if self.last_sample and now>self.last_sample else 0
  predictive=used>memory_limit*160//232 and used+15*growth>=forecast
  state=replace(self,limit=current,last_sample=now,last_used=used)
  if used>=soft or predictive:
   return replace(state,limit=max(1,current//2),blocked_generation=len(self.completed),last_growth=now)
  ordinary_soft,_=memory_thresholds(2,memory_limit)
  if current<self.maximum and used<ordinary_soft and now-self.last_growth>=self.cooldown and len(self.completed)>self.blocked_generation and available>=self.reserve+(current+1)*self.estimate+self.estimate//3:
   return replace(state,limit=current+1,last_growth=now,blocked_generation=len(self.completed))
  return state

 def may_dispatch(self,available,inflight):
  return inflight<self.limit and available>=self.reserve+(inflight+1)*self.estimate
