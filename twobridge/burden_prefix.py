"""Exact-cost adjacent order descent, stopping at a frontier budget.

Incomplete contractions produce a prefix result, never a full local certificate.
No matrices or annihilation computation are invoked.
"""
import copy
import burden_minimize as M
import structural_burden as B
from structural_burden import U

def refine(spec,cap=200000,max_passes=40):
    best=copy.deepcopy(spec);edges=U.edges_of(best);swaps=[];history=[]
    def pair(states,a,b,done):
        first,r1=M.step(states,a,edges,done,max_slots=cap)
        if first is None:return None
        both,r2=M.step(first,b,edges,done|{a},max_slots=cap)
        if both is None:return None
        return first,both,r1,r2
    for sweep in range(max_passes):
        states={():{(0,0,0,0):1}};done=set();changed=False;blocked=None
        for i in range(len(best['order'])-1):
            v,w=best['order'][i:i+2];old=pair(states,v,w,done);alt=pair(states,w,v,done)
            oldcost=sum(x['scalar_updates'] for x in old[2:]) if old else None
            altcost=sum(x['scalar_updates'] for x in alt[2:]) if alt else None
            if alt and (old is None or altcost<oldcost):
                if old:assert old[1]==alt[1]
                best['order'][i:i+2]=[w,v];states=alt[0];done.add(w);changed=True
                swaps.append({'pass':sweep,'position':i,'old_pair_work':oldcost,'new_pair_work':altcost})
            elif old:states=old[0];done.add(v)
            else:blocked=i;break
        history.append({'pass':sweep,'processed_pairs':len(done),'blocked_at_pair':blocked,'changed':changed})
        if not changed:break
    result={'slot_cap':cap,'swaps':swaps,'history':history,'complete':False,'no_improving_adjacent_swap':False}
    if blocked is None:
        poly,stats=B.audit(best,max_slots=cap);result.update(complete=True,stats=stats,polynomial=U.encode(poly),no_improving_adjacent_swap=not changed)
    return best,result
