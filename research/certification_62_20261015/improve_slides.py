"""Re-audit all 6_2 slides using the packed-sharing objective and broader orders."""
import copy,gzip,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
sys.path.insert(0,str(ROOT/'research/preparation_811_20261015'))
import structural_burden as B
import packed_polynomial_burden as P
from prepare_packed import capacity
from skein_store import Store,digest
from status import export_atomic
H=Path(__file__).resolve().parent
load=lambda p:json.loads(gzip.decompress(p.read_bytes()))

def measure(spec,limit=None):
    states={():{(0,0):(0,1,32,1)}};done=set();edges=B.U.edges_of(spec);work=0;peak=1
    for v in spec['order']:
        before=capacity(states);states,row=P.step(states,v,edges,done);done.add(v)
        work+=row['packed_updates']+row['template_updates'];peak=max(peak,before+capacity(states))
        if limit is not None and work>=limit:raise RuntimeError('incumbent reached')
        if peak>5_000_000:raise RuntimeError('search digit capacity exceeded')
    if set(states)-{()}:raise ValueError('unclosed boundary')
    out=P.unpack(states.get((),{}))
    for factor in [B.quotient(B.U.decode(spec['factor'])),B.quotient(B.G.factor_loops(spec['loops']).d)]:out=B.U.multiply(out,factor)
    return out,{'packed_and_template_updates':work,'peak_digit_capacity':peak}

def main():
    old=load(ROOT/'research/burden_expanded_62_20261015/slides.json.gz')['records']
    store=Store(ROOT/'out/certification_62_20261015/search.sqlite');records=[]
    for row in old:
        key=f"{row['diagram']}:{row['core_power']}";identity=digest({'schema':'packed-order-search-v1','row':row})
        result=store.get(identity,'result',0)
        if result is None:
            started=time.monotonic();poly,baseline=measure(row['selected_spec']);assert B.U.encode(poly)==row['polynomial']
            best=copy.deepcopy(row['selected_spec']);best_stats=baseline;best_moves=row['selected_moves'];trials=[];seen=set()
            for seed,spec,moves in [('previous',row['selected_spec'],row['selected_moves']),('source',row['source_spec'],[])]:
                n=len(spec['order'])
                for reverse in [False,True]:
                    order=spec['order'][::(-1 if reverse else 1)]
                    for start in sorted({0,*[k*n//8 for k in range(8)]}):
                        candidate=dict(spec,order=order[start:]+order[:start]);sha=digest(candidate)
                        if sha in seen:continue
                        seen.add(sha);trial={'seed':seed,'reverse':reverse,'start':start}
                        try:
                            p,stats=measure(candidate,best_stats['packed_and_template_updates'])
                            assert p==poly
                            best,best_stats,best_moves=candidate,stats,moves;trial['improved']=stats
                        except RuntimeError as error:trial['excluded']=str(error)
                        trials.append(trial)
            B.replay_moves(row['source_spec'],best_moves,best)
            exact,native=B.audit(best);assert exact==poly
            result={'diagram':row['diagram'],'core_power':row['core_power'],'source_spec':row['source_spec'],
                    'selected_spec':best,'selected_moves':best_moves,'polynomial':row['polynomial'],
                    'baseline':baseline,'selected':best_stats,'native_stats':native,'trials':trials,
                    'seconds':time.monotonic()-started,'minimum_claimed':False}
            store.put(identity,'result',0,result)
        records.append(result);print('SLIDE',key,result['baseline']['packed_and_template_updates'],'->',result['selected']['packed_and_template_updates'],flush=True)
    export_atomic(H/'slides.json.gz',gzip.compress(json.dumps({'complete':True,'records':records},sort_keys=True).encode(),mtime=0))
    print('COMPLETE',sum(r['baseline']['packed_and_template_updates'] for r in records),'->',sum(r['selected']['packed_and_template_updates'] for r in records),flush=True)

if __name__=='__main__':main()
