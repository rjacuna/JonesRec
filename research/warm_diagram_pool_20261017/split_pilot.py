"""Experimental destination-owned splitting; no nested pools or production defaults."""
import argparse,gzip,hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'twobridge'))
import compact_packed as C
import packed_polynomial_burden as K
import prepare_shared as P
import u_laurent_engine as U
from parallel_backend import ProcessMap,parallel
from skein_store import Store
from enhanced_certification import export


def chunk_work(payload):
    destinations,pool=payload
    out=[];updates=0
    for target,terms in destinations:
        p={}
        for ident,shift,coefficient in terms:
            updates+=K.add_shift(p,pool[ident],shift,coefficient)
        out.append((target,p))
    return out,updates


def split_step(frontier,plan,mapper,stats,minimum=20000):
    start=time.perf_counter();groups={};factors={};prep=0
    if frontier.boundary!=plan.boundary:raise ValueError('boundary mismatch')
    for code,ident in sorted(frontier.states.items()):
        for which,exponent in enumerate((-1,1)):
            target,loops=C.C.transition(code,plan,which)
            if loops not in factors:factors[loops]=K.B.quotient(K.B.G.factor_loops(loops).d)
            for (a,b,c,d),coefficient in factors[loops].items():
                label=target,ident,(a+exponent,b,c,d)
                groups[label]=groups.get(label,0)+coefficient;prep+=1
    destinations={};cost={}
    for (target,ident,shift),coefficient in groups.items():
        if coefficient:
            destinations.setdefault(target,[]).append((ident,shift,coefficient))
            cost[target]=cost.get(target,0)+len(frontier.polynomials[ident])
    stats['group_seconds']+=time.perf_counter()-start
    start=time.perf_counter();updates=0
    if sum(cost.values())>=minimum and len(destinations)>1:
        count=min(8,len(destinations));bins=[[] for _ in range(count)];weights=[0]*count
        for target in sorted(destinations,key=lambda t:-cost[t]):
            i=min(range(count),key=lambda i:weights[i]);weights[i]+=cost[target]
            bins[i].append((target,destinations[target]))
        payloads=[]
        for group in bins:
            refs={ident for _,terms in group for ident,_,_ in terms}
            payloads.append((group,{ident:dict(frontier.polynomials[ident]) for ident in refs}))
        new={}
        for rows,n in mapper.map(payloads,key={'layer':stats['layers']}):
            new.update(rows);updates+=n
        stats['split_layers']+=1
    else:
        new={}
        for target,terms in destinations.items():
            p=new.setdefault(target,{})
            for ident,shift,coefficient in terms:updates+=K.add_shift(p,frontier.polynomials[ident],shift,coefficient)
    stats['arithmetic_transport_seconds']+=time.perf_counter()-start
    start=time.perf_counter();states={};ids={};pool=[]
    for key in destinations:
        p=new[key]
        if not p:continue
        signature=tuple(sorted((m,v[:3]) for m,v in p.items()))
        if signature not in ids:ids[signature]=len(pool);pool.append(p)
        states[key]=ids[signature]
    result=C._owned(plan.next_boundary,states,pool)
    stats['intern_seconds']+=time.perf_counter()-start;stats['layers']+=1
    return result,{'packed_updates':updates,'template_updates':prep,'states':len(frontier.states),
                  'unique_polynomials':len(frontier.polynomials),'packed_bins':result.bins,
                  'stored_polynomials':len(pool),'stored_bins':result.pool_bins}


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--directory',type=Path,required=True)
    ap.add_argument('--split',action='store_true');ap.add_argument('--labels',nargs='+',default=['U:5','V:5']);a=ap.parse_args()
    a.directory.mkdir(parents=True,exist_ok=False)
    rows={r['label']:r for r in json.loads(gzip.decompress((ROOT/'research/certification_62_20261015/prepared_inputs.json.gz').read_bytes()))}
    store=Store(a.directory/'pilot.sqlite');sources=P.source_identity();original=C.step;results=[]
    export(a.directory/'input.json',{'sources':sources,'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'split':a.split,'labels':a.labels})
    with parallel(4,['frontier']),ProcessMap('frontier',chunk_work) as mapper:
        for label in a.labels:
            stats=dict(group_seconds=0.,arithmetic_transport_seconds=0.,intern_seconds=0.,layers=0,split_layers=0)
            if a.split:C.step=lambda f,p:split_step(f,p,mapper,stats)
            started=time.perf_counter()
            poly,result=P.evaluate(rows[label]['input']['spec'],store,sources=sources,checkpoint_interval=10)
            elapsed=time.perf_counter()-started
            assert U.encode(poly)==rows[label]['result']['polynomial']
            assert result['packed_updates']==rows[label]['result']['packed_updates']
            assert result['template_updates']==rows[label]['result']['template_updates']
            record={'label':label,'seconds':elapsed,'exact_polynomial_and_counters':True,**stats}
            results.append(record);print(json.dumps(record),flush=True)
            export(a.directory/(label.replace(':','_')+'.json'),record)
        export(a.directory/'completed.json',{'split':a.split,'results':results})
    C.step=original

if __name__=='__main__':main()
