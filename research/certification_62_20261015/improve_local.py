"""Bounded local order and marked-R3 improvement under packed arithmetic cost."""
import copy,gzip,json,time
from improve_slides import ROOT,H,load,measure,B,Store,digest,export_atomic
import structural_envelope as C

def main():
    incoming=load(H/'slides.json.gz')['records'];store=Store(ROOT/'out/certification_62_20261015/search.sqlite');records=[]
    for old in incoming:
        task=digest({'schema':'packed-local-r3-search-v1','input':old});result=store.get(task,'result',0)
        if result is None:
            started=time.monotonic();best=copy.deepcopy(old['selected_spec']);stats=old['selected'];moves=old['selected_moves'];trials=[]
            for sweep in range(3):
                winner=None;n=len(best['order']);positions=range(n-1) if stats['packed_and_template_updates']<20000 else sorted({i*(n-2)//15 for i in range(16)})
                candidates=[]
                for i in positions:
                    for size in [2,3]:
                        if i+size>n:continue
                        child=dict(best,order=list(best['order']));child['order'][i:i+size]=reversed(child['order'][i:i+size])
                        candidates.append((child,moves,{'order_position':i,'window':size}))
                for child,move in C.children(best):candidates.append((child,moves+[move],{'R3_face':move['face']}))
                for child,path,trial in candidates:
                    trial=dict(trial,sweep=sweep)
                    try:
                        poly,new=measure(child,stats['packed_and_template_updates'])
                        if B.U.encode(poly)!=old['polynomial']:raise ValueError('changed marked polynomial')
                        trial['updates']=new['packed_and_template_updates']
                        if winner is None or new['packed_and_template_updates']<winner[1]['packed_and_template_updates']:
                            winner=(child,new,path)
                    except RuntimeError as error:trial['excluded']=str(error)
                    trials.append(trial)
                if winner is None:break
                best,stats,moves=winner
            B.replay_moves(old['source_spec'],moves,best)
            poly,native=B.audit(best);assert B.U.encode(poly)==old['polynomial']
            result=dict(old,selected_spec=best,selected_moves=moves,selected=stats,native_stats=native,
                        local_trials=trials,local_seconds=time.monotonic()-started,minimum_claimed=False)
            store.put(task,'result',0,result)
        records.append(result);print('LOCAL',old['diagram'],old['core_power'],old['selected']['packed_and_template_updates'],'->',result['selected']['packed_and_template_updates'],flush=True)
    output={'complete':True,'records':records,'baseline_packed_updates':sum(r['baseline']['packed_and_template_updates'] for r in records),
            'selected_packed_updates':sum(r['selected']['packed_and_template_updates'] for r in records),'minimum_claimed':False}
    export_atomic(H/'slides_local.json.gz',gzip.compress(json.dumps(output,sort_keys=True).encode(),mtime=0));print('COMPLETE',output['baseline_packed_updates'],'->',output['selected_packed_updates'],flush=True)

if __name__=='__main__':main()
