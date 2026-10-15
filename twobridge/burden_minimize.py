"""Deeper marked-skein search and exact fixed-graph order minima.

Objective: scalar multiply-adds, subject to a fixed family frontier-slot cap.
No claim of a global minimum over all marked presentations.
"""
import argparse,copy,gzip,json,random,time
from pathlib import Path
import structural_burden as B
from structural_burden import U,G
from skein_store import digest


def step(states,v,edges,done,max_slots=None):
    new={};factors={};updates=0;rawslots=0;oldslots=sum(map(len,states.values()))
    for key,poly in states.items():
        for exponent,pair in B.PAIRS:
            target,loops=G.step_match(key,v,pair,edges,done);lk=tuple(loops)
            if lk not in factors:factors[lk]=B.quotient(G.factor_loops(loops).d)
            factor=factors[lk];dst=new.setdefault(target,{})
            for (a,b,c,d),coeff in poly.items():
                for (aa,bb,cc,dd),fc in factor.items():
                    m=(a+aa+exponent,b+bb,c+cc,d+dd)
                    if m not in dst:rawslots+=1
                    dst[m]=dst.get(m,0)+coeff*fc;updates+=1
                    if max_slots is not None and oldslots+rawslots>max_slots:return None,{'infeasible_slot_lower_bound':oldslots+rawslots}
    states={k:{m:c for m,c in p.items() if c} for k,p in new.items() if any(p.values())}
    return states,{'live_slots':oldslots+rawslots,'scalar_updates':updates,'states':len(states),'terms':sum(map(len,states.values()))}


def refine_order(spec,cap,max_passes=30):
    spec=copy.deepcopy(spec);out,stats=B.audit(spec);edges=U.edges_of(spec)
    assert stats['peak_live_monomial_slots']<=cap
    trace=copy.deepcopy(stats['trace']);work=stats['scalar_updates'];moves=[];local=False
    for sweep in range(max_passes):
        states={():{(0,0,0,0):1}};done=set();changed=False
        for i in range(len(spec['order'])-1):
            v,w=spec['order'][i:i+2]
            first,old1=step(states,v,edges,done);both,old2=step(first,w,edges,done|{v})
            altfirst,new1=step(states,w,edges,done,max_slots=cap)
            if altfirst is None:states=first;done.add(v);continue
            altboth,new2=step(altfirst,v,edges,done|{w},max_slots=cap)
            if altboth is None:states=first;done.add(v);continue
            assert both==altboth,'subset frontier depends on order'
            assert (old1['scalar_updates'],old2['scalar_updates'])==(trace[i]['scalar_updates'],trace[i+1]['scalar_updates'])
            delta=new1['scalar_updates']+new2['scalar_updates']-old1['scalar_updates']-old2['scalar_updates']
            if delta<0 and max(new1['live_slots'],new2['live_slots'])<=cap:
                spec['order'][i:i+2]=[w,v];trace[i]=dict(new1,layer=i+1);trace[i+1]=dict(new2,layer=i+2)
                work+=delta;moves.append({'sweep':sweep,'position':i,'delta_updates':delta});changed=True
                states=altfirst;done.add(w)
            else:states=first;done.add(v)
        if not changed:local=True;break
    final,checked=B.audit(spec);assert final==out and checked['scalar_updates']==work and checked['peak_live_monomial_slots']<=cap
    return spec,checked,{'passes':sweep+1 if max_passes else 0,'swaps':moves,'no_improving_adjacent_swap':local,'scope':'fixed graph, all adjacent order swaps, work objective under fixed slot cap'}


def exact_orders(spec,cap,max_n=9):
    """All subsets and all incoming transitions; exact shortest path on DAG.

    Each subset's frontier is independently checked against every incoming
    ordering edge. Thus the edge costs depend only on subset and next vertex.
    """
    n=len(spec['order']);assert n<=max_n
    edges=U.edges_of(spec);states={0:{():{(0,0,0,0):1}}};cost={0:0};orders={0:[]};peaks={0:1};records=[];transitions=0
    for depth in range(n):
        nextstates={};nextcost={};nextorders={};nextpeaks={};layer=[]
        for mask,frontier in states.items():
            done={v for v in range(n) if mask>>v&1}
            for v in range(n):
                if mask>>v&1:continue
                new,row=step(frontier,v,edges,done);dest=mask|1<<v;transitions+=1
                if dest in nextstates:assert nextstates[dest]==new
                else:nextstates[dest]=new
                layer.append([mask,v,row['live_slots'],row['scalar_updates']])
                if mask not in cost or row['live_slots']>cap:continue
                score=(cost[mask]+row['scalar_updates'],max(peaks[mask],row['live_slots']))
                if dest not in nextcost or score<(nextcost[dest],nextpeaks[dest]):
                    nextcost[dest],nextpeaks[dest]=score;nextorders[dest]=orders[mask]+[v]
        records.extend(layer);states=nextstates;cost=nextcost;orders=nextorders;peaks=nextpeaks
    full=(1<<n)-1;assert full in cost
    chosen=copy.deepcopy(spec);chosen['order']=orders[full];out,stats=B.audit(chosen)
    final=states[full];assert set(final)<={()}
    # Final factor costs are subset/order independent and included by audit.
    final_cost=stats['scalar_updates']-cost[full];assert final_cost>=0
    proof={'crossings':n,'subsets':1<<n,'all_incoming_transitions':transitions,'transition_costs':records,'slot_cap':cap,'minimum_scalar_updates':stats['scalar_updates'],'optimal_peak_slots':stats['peak_live_monomial_slots'],'order':chosen['order'],'scope':'all crossing orders of this fixed marked graph, under the stated slot cap','frontier_order_independence_checked_on_every_edge':True,'final_factor_updates':final_cost}
    assert transitions==n*(1<<(n-1)) if n else transitions==0
    return chosen,stats,proof


def run(source_path,output,rounds=18,seeds=2,candidates=8,after=None):
    source_path=Path(source_path);old=json.loads(gzip.decompress(source_path.read_bytes()));assert old['all_required_inputs_completed']
    if after:
        previous=json.loads(gzip.decompress(Path(after).read_bytes()));assert previous['complete']
    output=Path(output);output.mkdir(parents=True,exist_ok=True);target=output/'receipt.json.gz';assert not target.exists()
    cap=old['selected_burden']['peak_live_monomial_slots'];rows=[]
    result={'knot':old['knot'],'source_receipt_sha256':digest(old),'source_receipt_path':str(source_path),'slot_cap':cap,'objective':'minimum total scalar updates subject to fixed family peak slot cap','settings':{'rounds':rounds,'seeds':seeds,'candidates_per_seed':candidates},'after_sha256':digest(previous) if after else None,'records':rows,'complete':False}
    checkpoint=output/'checkpoint.json.gz'
    if checkpoint.exists():
        saved=json.loads(gzip.decompress(checkpoint.read_bytes()))
        assert saved['source_receipt_sha256']==result['source_receipt_sha256']
        result=saved;rows=result['records']
    completed={(r['diagram'],r['core_power']) for r in rows}
    print('START',old['knot'],'cap',cap,'resume',len(completed),flush=True)
    for row in old['records']:
        if (row['diagram'],row['core_power']) in completed:continue
        start=time.perf_counter();source=row['selected_spec'];best,bs,local=refine_order(source,cap);path=list(row['selected_moves']);trials=[]
        assert U.encode(B.audit(best)[0])==row['merged_polynomial']
        for seed in range(seeds):
            pool,walk=B.variants(best,rounds=rounds,neighbors=4,beam=70,budget=3000,seed=701+seed*137+row['core_power'])
            # Four best guessed plans plus candidates from other walk depths.
            diverse=pool[:min(4,candidates)];rng=random.Random(811+seed)
            rest=pool[4:];rng.shuffle(rest);diverse+=rest[:max(0,candidates-len(diverse))]
            seedbase=best;seedpath=list(path);winner=None
            for guess,candidate,moves in diverse:
                try:poly,cs=B.audit(candidate)
                except RuntimeError:continue
                assert U.encode(poly)==row['merged_polynomial']
                if cs['peak_live_monomial_slots']>cap:continue
                # Local order descent also makes a mediocre guess competitive.
                if cs['scalar_updates']<bs['scalar_updates']*1.25:
                    candidate,cs,cert=refine_order(candidate,cap,max_passes=8)
                else:cert=None
                trials.append({'seed':seed,'guess':guess,'work':cs['scalar_updates'],'slots':cs['peak_live_monomial_slots']})
                if (cs['scalar_updates'],cs['peak_live_monomial_slots'])<(bs['scalar_updates'],bs['peak_live_monomial_slots']):
                    B.replay_moves(seedbase,moves,candidate);bs=cs;winner=(candidate,seedpath+moves)
            if winner:best,path=winner
        best,bs,local=refine_order(best,cap,max_passes=40)
        exact=None
        if len(best['order'])<=9:
            best,bs,exact=exact_orders(best,cap)
            best,bs,local=refine_order(best,cap)
        B.replay_moves(row['baseline_spec'],path,best)
        aa,_=B.audit(row['baseline_spec'],merge_meridians=False);bb,_=B.audit(best,merge_meridians=False);assert aa==bb
        assert bs['scalar_updates']<=row['selected_stats']['scalar_updates'] and bs['peak_live_monomial_slots']<=cap
        entry={'diagram':row['diagram'],'core_power':row['core_power'],'baseline_spec':row['baseline_spec'],'previous_spec':source,'selected_spec':best,'previous_stats':row['selected_stats'],'selected_stats':bs,'selected_moves':path,'merged_polynomial':row['merged_polynomial'],'unmerged_polynomial':U.encode(bb),'order_local_certificate':local,'exact_order_certificate':exact,'trials':trials,'seconds':time.perf_counter()-start}
        rows.append(entry);(output/'checkpoint.json.gz').write_bytes(gzip.compress(json.dumps(result).encode(),mtime=0))
        print(json.dumps({'diagram':row['diagram'],'power':row['core_power'],'old':row['selected_stats']['scalar_updates'],'new':bs['scalar_updates'],'slots':bs['peak_live_monomial_slots'],'local':local['no_improving_adjacent_swap'],'exact_orders':bool(exact),'seconds':entry['seconds']}),flush=True)
    result.update(complete=True,previous_burden=old['selected_burden'],selected_burden={'peak_live_monomial_slots':max(r['selected_stats']['peak_live_monomial_slots'] for r in rows),'scalar_updates':sum(r['selected_stats']['scalar_updates'] for r in rows)},exact_fixed_graph_minima=sum(r['exact_order_certificate'] is not None for r in rows))
    target.write_bytes(gzip.compress(json.dumps(result).encode(),mtime=0));print('COMPLETE',old['knot'],result['selected_burden'],flush=True)
    return result

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('source');ap.add_argument('output');ap.add_argument('--rounds',type=int,default=18);ap.add_argument('--seeds',type=int,default=2);ap.add_argument('--candidates',type=int,default=8);ap.add_argument('--after');args=ap.parse_args()
    run(args.source,args.output,args.rounds,args.seeds,args.candidates,args.after)
