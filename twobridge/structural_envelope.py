"""Cheap, certified local descent of a conservative skein frontier envelope.

This objective bounds transition multiply-adds; it is NOT an exact cost census.
All adjacent order swaps and marked R3 moves with deterministic reductions are
checked. R2 births, simultaneous order/R3 moves, and core reroutings are absent.
"""
import copy
from functools import lru_cache
import structural_burden as B
from structural_burden import U,G
from skein_store import digest

@lru_cache(None)
def matchings(c):
    assert c>=0 and c%2==0
    out=1
    for j in range(1,c,2):out*=j
    return out

def winding_choices(spec):
    e=U.edges_of(spec);w=[0,0]
    for h,(other,z) in e.items():
        if h<other:
            for j in range(2):w[j]+=abs(z[j])
    return (2*w[0]+1)*(2*w[1]+1),w

def slots(i,c,d):
    # Each open state is a matching with two integral windings per path.
    # At most 2*i circles have closed: |A-degree|<=5*i, x,y-degree<=2*i.
    return matchings(c)*d**(c//2)*(10*i+1)*(2*i+1)**2 if i else 1

def profile(spec):
    e=U.edges_of(spec);done=set();cuts=[];c=0
    assert sorted(spec['order'])==list(range(len(e)//4))
    for v in spec['order']:
        for h in range(4):
            other,z=e[v,h]
            if other[0]!=v:c+=-1 if other[0] in done else 1
        done.add(v);cuts.append(c)
    assert c==0
    return {'cuts':cuts,'peak_cut':max(cuts,default=0),'crossings':len(cuts),'cut_area':sum(cuts)}

def measure(spec):
    p=profile(spec);d,w=winding_choices(spec);s=[1]+[slots(i,c,d) for i,c in enumerate(p['cuts'],1)]
    # Up to two closed circles per smoothing, each with at most two terms.
    # Two smoothings hence at most eight coefficient updates per old slot.
    work=8*sum(s[:-1]);peak=max((a+b for a,b in zip(s,s[1:])),default=1)
    return {'transition_update_bound':work,'peak_frontier_slot_bound':peak,'winding_budgets':w,'peak_cut':p['peak_cut'],'crossings':p['crossings'],'cut_area':p['cut_area']}

def refine(spec,cap):
    best=copy.deepcopy(spec);e=U.edges_of(best);d,_=winding_choices(best)
    cuts=profile(best)['cuts'];s=[1]+[slots(i,c,d) for i,c in enumerate(cuts,1)]
    work=8*sum(s[:-1]);swaps=0;passes=0
    while True:
        passes+=1;changed=False;done=set()
        for i in range(len(best['order'])-1):
            v,w=best['order'][i:i+2];before=cuts[i-1] if i else 0
            # Boundary change when processing w before v; loops contribute 0.
            c=before+sum(1 if e[w,h][0][0] not in done else -1 for h in range(4) if e[w,h][0][0]!=w)
            t=slots(i+1,c,d);delta=8*(t-s[i+1])
            if delta<0 and max(s[i]+t,t+s[i+2])<=cap:
                best['order'][i:i+2]=[w,v];cuts[i]=c;s[i+1]=t;work+=delta;swaps+=1;changed=True;done.add(w)
            else:done.add(v)
        if not changed:break
    m=measure(best);assert m['transition_update_bound']==work and m['peak_frontier_slot_bound']<=cap
    return best,m,{'no_improving_adjacent_swap':True,'passes':passes,'accepted_swaps':swaps}

def children(spec):
    for face in G.r3_faces(U.edges_of(spec)):
        ee=G.r3(U.edges_of(spec),face);ee,extra,counts=G.simplify(ee)
        vertices=sorted({v for v,h in ee});ren={v:i for i,v in enumerate(vertices)}
        normalized=B.normalize(ee)
        child=copy.deepcopy(spec);child.update(edges=B.encoded(normalized),factor=U.encode((G.Poly(U.decode(spec['factor']))*extra).d),order=[ren[v] for v in spec['order'] if v in ren],contracted_crossings=len(vertices),**G.component_data(normalized))
        move={'face':[list(h) for h in face],'R1_R2_counts':counts,'extra_factor':U.encode(extra.d),'result_edges_sha256':digest(child['edges']),'result_order':child['order']}
        yield child,move

def minimize(spec):
    baseline=measure(spec);cap=baseline['peak_frontier_slot_bound'];best=copy.deepcopy(spec);path=[];history=[]
    while True:
        best,m,ordercert=refine(best,cap);tests=[];winner=None;score=m['transition_update_bound']
        for child,move in children(best):
            cm=measure(child);tests.append({'face':move['face'],**cm})
            if cm['peak_frontier_slot_bound']<=cap and cm['transition_update_bound']<score:
                score=cm['transition_update_bound'];winner=child,move
        history.append({'measure':m,'order':ordercert,'R3_neighbors':len(tests)})
        if winner is None:break
        best,move=winner;path.append(move)
    B.replay_moves(spec,path,best)
    return best,{'baseline':baseline,'selected':m,'slot_cap':cap,'moves':path,'history':history,'order_local_certificate':ordercert,'R3_local_certificate':{'complete':True,'neighbors':tests},'scope':'transition workload upper envelope, fixed baseline envelope slot cap; adjacent order swaps and single admissible marked R3 plus deterministic reductions with inherited order'}

def verify(source,selected,receipt):
    B.replay_moves(source,receipt['moves'],selected);cap=receipt['slot_cap'];m=measure(selected)
    assert measure(source)==receipt['baseline'] and m==receipt['selected']
    again,mm,cert=refine(selected,cap);assert again['order']==selected['order'] and cert['accepted_swaps']==0
    tests=[]
    for child,move in children(selected):
        cm=measure(child);tests.append({'face':move['face'],**cm})
        assert cm['peak_frontier_slot_bound']>cap or cm['transition_update_bound']>=m['transition_update_bound']
    assert tests==receipt['R3_local_certificate']['neighbors']
    return True
