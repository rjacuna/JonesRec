"""Exact subset-DP reordering inside windows of a marked diagram.

Unlike adjacent descent, this crosses intermediate worse orders. The optimized
objective remains coefficient updates under a fixed live-frontier slot cap.
"""
import copy
import burden_minimize as M
import structural_burden as B
from structural_burden import U

def window(states,done,vertices,edges,cap):
    frontiers={0:states};cost={0:0};paths={0:[]};peaks={0:1};traces={0:[]};tests=0
    for depth in range(len(vertices)):
        nf={};nc={};np={};npeak={};nt={}
        for mask,frontier in frontiers.items():
            completed=done|{v for j,v in enumerate(vertices) if mask>>j&1}
            for j,v in enumerate(vertices):
                if mask>>j&1:continue
                out,row=M.step(frontier,v,edges,completed,max_slots=cap);tests+=1
                if out is None:continue
                target=mask|1<<j
                if target in nf:assert nf[target]==out
                else:nf[target]=out
                score=(cost[mask]+row['scalar_updates'],max(peaks[mask],row['live_slots']))
                if target not in nc or score<(nc[target],npeak[target]):nc[target],npeak[target]=score;np[target]=paths[mask]+[v];nt[target]=traces[mask]+[row]
        frontiers,cost,paths,peaks,traces=nf,nc,np,npeak,nt
    full=(1<<len(vertices))-1
    assert full in cost,'starting order must be feasible'
    return paths[full],cost[full],frontiers[full],tests,traces[full]

def refine(spec,cap,block=4,max_passes=8,stride=1):
    best=copy.deepcopy(spec);poly,stats=B.audit(best);edges=U.edges_of(best);accepted=[];checks=0;complete=False
    assert stats['peak_live_monomial_slots']<=cap
    for sweep in range(max_passes):
        states={():{(0,0,0,0):1}};done=set();changed=False;i=0
        while i<len(best['order']):
            k=min(block,len(best['order'])-i)
            if k>=2 and i%stride==sweep%stride:
                vertices=best['order'][i:i+k];order,work,end,tests,rows=window(states,done,vertices,edges,cap);checks+=tests
                oldwork=sum(r['scalar_updates'] for r in stats['trace'][i:i+k])
                if work<oldwork:
                    previous=list(best['order']);best['order'][i:i+k]=order
                    cs=copy.deepcopy(stats);cs['scalar_updates']+=work-oldwork
                    cs['trace'][i:i+k]=[dict(r,layer=i+j+1) for j,r in enumerate(rows)]
                    cs['peak_live_monomial_slots']=max(r['live_slots'] for r in cs['trace'])
                    assert cs['peak_live_monomial_slots']<=cap
                    accepted.append({'pass':sweep,'position':i,'before':vertices,'after':order,'delta':work-oldwork});stats=cs;changed=True
            v=best['order'][i];states,row=M.step(states,v,edges,done,max_slots=cap);assert states is not None;done.add(v);i+=1
        if not changed and stride==1:complete=True;break
    checked,final=B.audit(best);assert checked==poly and final['scalar_updates']==stats['scalar_updates']
    return best,final,{'block_size':block,'passes':sweep+1,'all_windows_no_improvement':complete,'transition_tests':checks,'accepted':accepted,'scope':'all permutations of every contiguous window up to block_size, fixed graph and slot cap'}
