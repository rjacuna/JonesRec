"""Cost-guided marked-diagram search and exact merged-engine burden audit.

Run with Sage's Python. No stores or production workers are modified.
The guess is a capped coefficient-free topology census. Acceptance uses
complete integer Laurent evaluation, not the guess or elapsed time.
"""
import argparse
import copy
import gzip
import json
from pathlib import Path
import random
import time
import graph_bracket as G
import u_laurent_engine as U
from skein_store import digest

PAIRS=U.PAIRS
VERSION='structural-burden-v1'

def normalize(e):
    ren={v:i for i,v in enumerate(sorted({v for v,h in e}))}
    return G.relabel_edges(e,ren)

def encoded(e):return [[v,h,u,k,*w] for (v,h),((u,k),w) in sorted(e.items())]

def profile(spec):
    e=U.edges_of(spec);done=set();cuts=[]
    assert sorted(spec['order'])==list(range(len(e)//4))
    for v in spec['order']:
        done.add(v);cuts.append(sum(u not in done for (w,h),((u,k),z) in e.items() if w in done))
    return {'peak_cut':max(cuts,default=0),'cut_area':sum(cuts),'crossings':len(cuts),'cuts':cuts}

def quotient(p):
    out={}
    for (a,b,c,d),v in p.items():
        m=(a,b+c,0,d);out[m]=out.get(m,0)+v
    return {m:c for m,c in out.items() if c}

def guess(spec,budget=4000):
    """A reproducible heuristic; no coefficients and no guarantee of ranking."""
    edges=U.edges_of(spec);states={()};done=set();visits=0;work=0;peak=1;layers=0
    pr=profile(spec);estimated=[]
    for i,v in enumerate(spec['order']):
        if visits+len(states)>budget:break
        visits+=len(states);new=set()
        for key in states:
            for exponent,pair in PAIRS:new.add(G.step_match(key,v,pair,edges,done)[0])
        states=new;done.add(v);layers=i+1;peak=max(peak,len(states))
        # Linear support growth is only a heuristic, calibrated by exact audit.
        estimated.append(max(1,len(states))*(i+2));work+=2*len(states)*(i+2)
    censored=layers<len(spec['order'])
    if censored:
        cut=pr['cuts'][layers-1] if layers else 0
        for i in range(layers,len(spec['order'])):
            estimate=max(1,len(states))*2**max(-12,min(20,(pr['cuts'][i]-cut)//2))
            estimate=int(max(1,estimate))*(i+2);estimated.append(estimate);work+=2*estimate
    return {'estimated_peak_slots':max(estimated,default=1),'estimated_scalar_updates':work,
            'topology_visits':visits,'topology_layers':layers,'censored':censored,
            'observed_peak_topology_states':peak,**{k:v for k,v in pr.items() if k!='cuts'}}

def guess_key(g):return (g['estimated_peak_slots'],g['estimated_scalar_updates'],g['peak_cut'],g['crossings'])

def audit(spec,max_slots=2000000,max_updates=200000000,progress=None,merge_meridians=True):
    """Exact serial v3 merged arithmetic plus deterministic operation counts.

    Memory measure: maximum polynomial dictionary slots simultaneously held
    in old and new frontiers, including zero entries before normalization.
    Work measure: integer coefficient multiply-adds in the sparse polynomial
    transition and the two final factor multiplications. It excludes hash,
    connectivity, allocation, checkpoint and parallel scheduling costs.
    """
    transform=quotient if merge_meridians else dict
    e=U.edges_of(spec);states={():{(0,0,0,0):1}};done=set();peakslots=1;peakstates=1;updates=0;rows=[];start=time.perf_counter()
    for i,v in enumerate(spec['order']):
        new={};factors={};oldslots=sum(map(len,states.values()));layerupdates=0;rawslots=0
        for key,poly in states.items():
            for exponent,pair in PAIRS:
                target,loops=G.step_match(key,v,pair,e,done);lk=tuple(loops)
                if lk not in factors:factors[lk]=transform(G.factor_loops(loops).d)
                factor=factors[lk];dst=new.setdefault(target,{})
                for (a,b,c,d),coeff in poly.items():
                    for (aa,bb,cc,dd),fc in factor.items():
                        m=(a+aa+exponent,b+bb,c+cc,d+dd)
                        if m not in dst:rawslots+=1
                        dst[m]=dst.get(m,0)+coeff*fc;layerupdates+=1
                if oldslots+rawslots>max_slots or updates+layerupdates>max_updates:
                    raise RuntimeError(f'exact audit budget exceeded at layer {i+1}: slots={oldslots+rawslots}, updates={updates+layerupdates}')
        updates+=layerupdates;peakslots=max(peakslots,oldslots+rawslots)
        states={k:{m:c for m,c in p.items() if c} for k,p in new.items() if any(p.values())};done.add(v)
        peakstates=max(peakstates,len(states));row={'layer':i+1,'states':len(states),'terms':sum(map(len,states.values())),'live_slots':oldslots+rawslots,'scalar_updates':layerupdates};rows.append(row)
        if progress and ((i+1)%20==0 or i+1==len(spec['order'])):progress(row)
    assert set(states)<= {()}
    def mul(a,b):
        nonlocal updates
        updates+=len(a)*len(b)
        return U.multiply(a,b)
    out=mul(mul(states.get((),{}),transform(U.decode(spec['factor']))),transform(G.factor_loops(spec['loops']).d))
    stats={'peak_live_monomial_slots':peakslots,'scalar_updates':updates,'peak_states':peakstates,
           'layers':len(spec['order']),'final_terms':len(out),'seconds':time.perf_counter()-start,'trace':rows,
           'domain':('ZZ[A^+-1,x,y], xprime=x' if merge_meridians else 'ZZ[A^+-1,x,xprime,y]'),'metric_version':VERSION}
    return out,stats

def dominates(a,b):
    keys=('peak_live_monomial_slots','scalar_updates')
    return all(a[k]<=b[k] for k in keys) and any(a[k]<b[k] for k in keys)

def variants(spec,rounds=8,neighbors=4,beam=50,budget=4000,seed=52):
    """Burden-guided R3/R1/R2 walk, preserving a replayable move sequence.

    Periodic exploratory steps permit worse heuristic scores. R2 births and
    arbitrary core reroutings are not implemented in this first version.
    """
    rng=random.Random(seed);current=copy.deepcopy(spec);path=[];seen=set();records=[];pool=[]
    for step in range(rounds):
        edges=U.edges_of(current);faces=G.r3_faces(edges);rng.shuffle(faces);children=[]
        for face in faces[:neighbors]:
            ee=G.r3(edges,face);ee,extra,counts=G.simplify(ee);ee=normalize(ee)
            child=copy.deepcopy(current);child.update(edges=encoded(ee),factor=U.encode((G.Poly(U.decode(current['factor']))*extra).d),contracted_crossings=len(ee)//4,**G.component_data(ee))
            child['order']=G.crossing_order(ee,beam_width=beam)
            # Random labels change the set of starting prefixes retained by beam.
            if step%2:
                labs=list(range(len(ee)//4));rng.shuffle(labs);inv={v:i for i,v in enumerate(labs)}
                rel={(labs[v],h):((labs[u],k),w) for (v,h),((u,k),w) in ee.items()}
                trial=[inv[v] for v in G.crossing_order(rel,beam_width=beam)]
                old=child['order'];child['order']=trial;tp=profile(child);child['order']=old;op=profile(child)
                if (tp['peak_cut'],tp['cut_area'])<(op['peak_cut'],op['cut_area']):child['order']=trial
            identity=digest({'edges':child['edges'],'order':child['order'],'factor':child['factor']})
            if identity in seen:continue
            seen.add(identity);g=guess(child,budget)
            move={'face':[list(h) for h in face],'R1_R2_counts':counts,'extra_factor':U.encode(extra.d),'result_edges_sha256':digest(child['edges']),'result_order':child['order']}
            children.append((g,child,path+[move]));records.append({'step':step,'guess':g,'identity':identity})
        if not children:break
        children.sort(key=lambda c:guess_key(c[0]));pool.extend(children)
        chosen=children[rng.randrange(len(children))] if step%4==3 else children[0]
        _,current,path=chosen
    # Also search alternate orders on the original assembled diagram.
    e=U.edges_of(spec)
    for trial in range(4):
        labs=list(range(len(e)//4));rng.shuffle(labs);inv={v:i for i,v in enumerate(labs)}
        rel={(labs[v],h):((labs[u],k),w) for (v,h),((u,k),w) in e.items()}
        child=copy.deepcopy(spec);child['order']=[inv[v] for v in G.crossing_order(rel,beam_width=beam)]
        g=guess(child,budget);pool.append((g,child,[]))
    pool.sort(key=lambda c:guess_key(c[0]))
    return pool,records

def replay_moves(source,moves,candidate):
    current=copy.deepcopy(source)
    for move in moves:
        e=U.edges_of(current);face=[tuple(h) for h in move['face']]
        assert face in G.r3_faces(e),'not an admissible marked R3 face'
        e=G.r3(e,face);e,extra,counts=G.simplify(e);e=normalize(e)
        assert counts==move['R1_R2_counts'] and U.encode(extra.d)==move['extra_factor']
        assert digest(encoded(e))==move['result_edges_sha256']
        current.update(edges=encoded(e),factor=U.encode((G.Poly(U.decode(current['factor']))*extra).d),order=move['result_order'],**G.component_data(e))
    assert current['edges']==candidate['edges'] and current['factor']==candidate['factor'] and current['loops']==candidate['loops']
    assert current.get('component_roles')==candidate.get('component_roles')
    profile(candidate)
    return True

def run_family(knot,output,rounds=6,neighbors=3,audit_candidates=4,guess_budget=3000,after=None):
    import snappy
    from le_geometry import peripheral,as_curve
    from slide_geometry import slide
    from k811_longitude_first_jet import basis
    from geometry_certificate import certify_polygon
    from u_support import support_witness
    output=Path(output);output.mkdir(parents=True,exist_ok=True)
    target=output/'receipt.json.gz'
    if target.exists():raise FileExistsError(target)
    checkpoint=output/'checkpoint.json.gz'
    if checkpoint.exists():raise FileExistsError(checkpoint)
    previous=None
    if after:
        previous=json.loads(gzip.decompress(Path(after).read_bytes()))
        assert previous['all_required_inputs_completed'] and previous['search_attempted']
    pair=snappy.Link(knot).exterior().is_two_bridge();b,p=map(int,pair);b%=p
    if b%2==0:b=p-b
    rank=(p+1)//2
    points={name:peripheral(p,b,slope)[0] for slope,name in enumerate(('U','V'))}
    points.update(zip(('left','right'),slide(p,b)))
    certificates={name:certify_polygon(poly) for name,poly in points.items()}
    support={name:support_witness(as_curve(points[name]),search=True) for name in ('U','V')}
    bound=max(min(s['intersections'][:2])+rank-1 for s in support.values());slide_max=max(0,bound-rank)
    result={'schema':VERSION,'knot':knot,'presentation':[p,b],'rank':rank,'support':support,'support_degree_bound':bound,'slide_maximum_core_power':slide_max,'polygon_certificates':certificates,'settings':{'rounds':rounds,'neighbors':neighbors,'audit_candidates':audit_candidates,'guess_budget':guess_budget},'after_receipt_sha256':digest(previous) if previous else None,'records':[],'search_attempted':True,'all_required_inputs_completed':False}
    print('START',knot,'presentation',p,b,'rank',rank,'slide max',slide_max,flush=True)
    for name in ('U','V','left','right'):
        for power in range(rank if name in ('U','V') else slide_max+1):
            start=time.perf_counter();base,_=U.compile_diagram([as_curve(points[name])]+basis(power),r3=200,beam=50)
            out,stats=audit(base);initial_guess=guess(base,guess_budget)
            selected=base;selected_stats=stats;selected_moves=[];selected_guess=initial_guess
            pool,walk=variants(base,rounds,neighbors,50,guess_budget,seed=52+power)
            tested=[];distinct=set()
            for g,candidate,moves in pool:
                identity=digest({'edges':candidate['edges'],'order':candidate['order'],'factor':candidate['factor']})
                if identity in distinct:continue
                distinct.add(identity)
                if len(tested)>=audit_candidates:break
                try:ans,cs=audit(candidate)
                except RuntimeError as error:
                    tested.append({'guess':g,'budget_rejection':str(error)});continue
                assert ans==out,'exact polynomial changed under proposed move'
                replay_moves(base,moves,candidate)
                tested.append({'guess':g,'stats':cs,'output_sha256':digest(U.encode(ans))})
                if dominates(cs,selected_stats):selected=candidate;selected_stats=cs;selected_moves=moves;selected_guess=g
            changed=dominates(selected_stats,stats)
            # Stronger equality before identifying meridians, for every change.
            full=None
            if changed:
                aa,ast=audit(base,merge_meridians=False);bb,bst=audit(selected,merge_meridians=False)
                assert aa==bb,'unmerged relative skein polynomial changed'
                full={'baseline':U.encode(aa),'selected':U.encode(bb),'equal':True}
            row={'diagram':name,'core_power':power,'baseline_spec':base,'selected_spec':selected,'baseline_stats':stats,'selected_stats':selected_stats,'baseline_guess':initial_guess,'selected_guess':selected_guess,'selected_moves':selected_moves,'walk':walk,'tested_candidates':tested,'merged_polynomial':U.encode(out),'unmerged_equality':full,'strictly_improved':changed,'seconds_search_and_audit':time.perf_counter()-start}
            result['records'].append(row)
            checkpoint.write_bytes(gzip.compress(json.dumps(result).encode(),mtime=0))
            print(json.dumps({'diagram':name,'power':power,'improved':changed,'slots_before':stats['peak_live_monomial_slots'],'slots_after':selected_stats['peak_live_monomial_slots'],'updates_before':stats['scalar_updates'],'updates_after':selected_stats['scalar_updates'],'seconds':row['seconds_search_and_audit']}),flush=True)
    def aggregate(which):
        rows=[r[which+'_stats'] for r in result['records']]
        return {'peak_live_monomial_slots':max(r['peak_live_monomial_slots'] for r in rows),'scalar_updates':sum(r['scalar_updates'] for r in rows),'summed_layers':sum(r['layers'] for r in rows)}
    result.update(all_required_inputs_completed=True,baseline_burden=aggregate('baseline'),selected_burden=aggregate('selected'),improved_inputs=sum(r['strictly_improved'] for r in result['records']))
    result['strict_family_burden_reduction']=dominates(result['selected_burden'],result['baseline_burden'])
    target.write_bytes(gzip.compress(json.dumps(result).encode(),mtime=0))
    print('COMPLETE',knot,result['improved_inputs'],result['baseline_burden'],result['selected_burden'],flush=True)
    return result


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--knot');ap.add_argument('--output')
    ap.add_argument('--verify',help='Replay and verify an existing receipt against the production engine')
    ap.add_argument('--rounds',type=int,default=6);ap.add_argument('--neighbors',type=int,default=3)
    ap.add_argument('--audit-candidates',type=int,default=4);ap.add_argument('--guess-budget',type=int,default=3000)
    ap.add_argument('--after',help='Completed predecessor receipt, pinning sequential experiments')
    args=ap.parse_args()
    if args.verify:
        verify_receipt(args.verify,args.after);return
    if not args.knot or not args.output:ap.error('--knot and --output are required for a search')
    run_family(args.knot,args.output,args.rounds,args.neighbors,args.audit_candidates,args.guess_budget,args.after)



def production_audit(spec):
    """Independently count the actual serial v3 engine without editing its file.

    Two anchored instrumentation sites count transition multiply-adds and
    old+raw-new polynomial slots. The existing final multiply function is
    wrapped to count its coefficient products. Normal engine arithmetic,
    caching, cancellation and loop handling execute unchanged.
    """
    import inspect
    import hashlib
    import longitude_laurent_engine as engine
    from parallel_backend import parallel
    from computation_resources import resources,Resources
    source=inspect.getsource(engine.evaluate)
    statement='dst[mon]=dst.get(mon,0)+c*cc'
    barrier='new=step((v,done,states.items()))'
    assert source.count(statement)==source.count(barrier)==1
    counter={'scalar_updates':0,'peak_live_monomial_slots':1}
    adapted=source.replace(statement,statement+"; _burden_counter['scalar_updates']+=1")
    adapted=adapted.replace(barrier,barrier+"\n                _burden_counter['peak_live_monomial_slots']=max(_burden_counter['peak_live_monomial_slots'],sum(map(len,states.values()))+sum(map(len,new.values())))")
    def counted_multiply(a,b,prime=None):
        counter['scalar_updates']+=len(a)*len(b)
        return engine.multiply(a,b,prime)
    namespace=dict(engine.__dict__,_burden_counter=counter,multiply=counted_multiply)
    exec(compile(adapted,'<structural-burden-production-audit>','exec'),namespace)
    with parallel(1),resources(Resources()):
        answer,stats=namespace['evaluate'](spec,store=None,merge_meridians=True)
    return answer,dict(counter,engine_version=engine.VERSION,source_sha256=hashlib.sha256(source.encode()).hexdigest(),engine_stats=stats)


def verify_receipt(path,after=None):
    """Re-execute move, generic equality and actual-engine count checks."""
    path=Path(path).resolve();receipt=json.loads(gzip.decompress(path.read_bytes()))
    assert receipt['all_required_inputs_completed']
    expected={(name,j) for name in ('U','V','left','right') for j in range(receipt['rank'] if name in ('U','V') else receipt['slide_maximum_core_power']+1)}
    assert len(receipt['records'])==len(expected) and {(r['diagram'],r['core_power']) for r in receipt['records']}==expected
    if after:
        previous=json.loads(gzip.decompress(Path(after).read_bytes()))
        assert previous['all_required_inputs_completed'] and receipt['after_receipt_sha256']==digest(previous)
    checks=[]
    for row in receipt['records']:
        replay_moves(row['baseline_spec'],row['selected_moves'],row['selected_spec'])
        results={}
        for which in ('baseline','selected'):
            out,stats=production_audit(row[which+'_spec']);expected_stats=row[which+'_stats']
            assert U.encode(out)==row['merged_polynomial']
            for key in ('scalar_updates','peak_live_monomial_slots'):assert stats[key]==expected_stats[key],(row['diagram'],row['core_power'],which,key)
            results[which]=stats
        if row['strictly_improved']:
            aa,_=audit(row['baseline_spec'],merge_meridians=False);bb,_=audit(row['selected_spec'],merge_meridians=False)
            assert aa==bb and U.encode(aa)==row['unmerged_equality']['baseline']==row['unmerged_equality']['selected']
            assert dominates(row['selected_stats'],row['baseline_stats'])
        else:
            assert row['baseline_spec']==row['selected_spec']
        checks.append({'diagram':row['diagram'],'core_power':row['core_power'],'production_counts':results,'relative_move_replay':True,'strictly_improved':row['strictly_improved']})
        print('VERIFIED',receipt['knot'],row['diagram'],row['core_power'],flush=True)
    for which in ('baseline','selected'):
        counts=[x['production_counts'][which] for x in checks]
        aggregate={'peak_live_monomial_slots':max(x['peak_live_monomial_slots'] for x in counts),'scalar_updates':sum(x['scalar_updates'] for x in counts)}
        for key,v in aggregate.items():assert v==receipt[which+'_burden'][key]
    assert dominates(receipt['selected_burden'],receipt['baseline_burden'])==receipt['strict_family_burden_reduction']
    result={'knot':receipt['knot'],'receipt_sha256':digest(receipt),'all_production_outputs_equal':True,'all_production_burden_counts_equal_auditor':True,'unmerged_equality_recomputed_for_every_improvement':True,'relative_move_replays_passed':True,'baseline':receipt['baseline_burden'],'selected':receipt['selected_burden'],'checks':checks,'strict_reduction':receipt['strict_family_burden_reduction']}
    (path.parent/'verification.json').write_text(json.dumps(result,indent=2)+'\n')
    print('COMPLETE',receipt['knot'],len(checks),result['strict_reduction'],flush=True)
    return result


if __name__=='__main__':main()
