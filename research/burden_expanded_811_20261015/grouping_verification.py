"""Independent definition-based template counts from an ordinary frontier."""
from collections import Counter
import structural_burden as B
import burden_minimize as M

def grouping_counts(spec,ss,fs):
 edges=B.U.edges_of(spec);states={():{(0,0,0,0):1}};done=set();sw=cw=prep=0
 for i,v in enumerate(spec['order']):
  a=Counter();b=Counter();lengths={};pr=0
  for key,p in states.items():
   frozen=tuple(sorted(p.items()));lengths[key]=len(p)
   for exponent,pair in B.PAIRS:
    target,loops=B.G.step_match(key,v,pair,edges,done)
    for (e,x,xp,y),coeff in B.quotient(B.G.factor_loops(loops).d).items():
     shift=(e+exponent,x,xp,y);a[target,frozen,shift]+=coeff;b[key,target,shift]+=coeff;pr+=1
  sc=sum(len(p) for (target,p,shift),coeff in a.items() if coeff);fc=sum(lengths[key] for (key,target,shift),coeff in b.items() if coeff)
  assert (sc,pr)==(ss['trace'][i]['application_updates'],ss['trace'][i]['template_updates'])
  assert (fc,pr)==(fs['trace'][i]['application_updates'],fs['trace'][i]['template_updates'])
  states,row=M.step(states,v,edges,done);done.add(v);sw+=sc;cw+=fc;prep+=pr
 p=states.get((),{})
 for factor in [B.quotient(B.U.decode(spec['factor'])),B.quotient(B.G.factor_loops(spec['loops']).d)]:
  cost=len(p)*len(factor);sw+=cost;cw+=cost;p=B.U.multiply(p,factor)
 assert sw+prep==ss['total_updates_including_templates'] and cw+prep==fs['total_updates_including_templates']
 return p
