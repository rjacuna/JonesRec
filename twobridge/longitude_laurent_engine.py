"""v3 exact meridian-quotient arithmetic; connectivity/winding unchanged.

Historical v2 is retained. All coefficients still use four exponent slots,
but the xprime exponent is zero in merged mode. No finite state guard.
"""
import time
from itertools import islice
from sage.all import is_prime
import graph_bracket as G
from u_laurent_engine import edges_of,encode,decode,multiply
from parallel_backend import ProcessMap,width
from skein_store import digest
from skein_checkpoints import save_frontier,load_frontier,frontier_chunks,latest_frontier
from computation_resources import current_resources
from certification_progress import report

VERSION='longitude-laurent-v3.0.0'
PAIRS=((-1,((0,1),(2,3))),(1,((0,3),(1,2))))


def quotient(poly):
    result={}
    for (e,a,b,d),c in poly.items():
        key=(e,a+b,0,d);result[key]=result.get(key,0)+c
    return {m:c for m,c in result.items() if c}


def evaluate(spec,store=None,task=None,prime=None,max_states=None,checkpoint_every=5,
             progress=False,merge_meridians=True):
    if prime is not None and (not is_prime(prime) or prime==2):raise ValueError('odd prime required')
    if checkpoint_every<1:raise ValueError('positive checkpoint cadence required')
    if store is not None and task is None:raise ValueError('task required')
    domain={'diagram':digest(spec),'prime':prime,'engine':VERSION,'merge_meridians':merge_meridians}
    if current_resources().frontier_storage=='disk':
        from disk_frontier import evaluate_disk
        if store:store.put(task,'coefficient_domain',0,domain)
        return evaluate_disk(spec,store,task,domain,VERSION,prime,max_states,checkpoint_every,
                             merge_meridians,stats_meridians=True)
    start=0;peak=1;states={():{(0,0,0,0):1}};started=time.monotonic()
    if store:
        store.put(task,'coefficient_domain',0,domain)
        start,saved=latest_frontier(store,task)
        if saved is not None:
            if saved['layer']!=start or not 0<=start<=len(spec['order']):raise ValueError('invalid checkpoint layer')
            states=load_frontier(store,task,saved);peak=saved['peak']
            if merge_meridians and any(m[2] for p in states.values() for m in p):raise ValueError('non-quotient checkpoint')
    edges=edges_of(spec);order=spec['order'];done=set(order[:start])
    report('kernel_started',task=task,resumed_layer=start,total_layers=len(order),states=len(states),backend=VERSION)
    def step(work):
        v,completed,chunk=work;new={};factors={}
        for key,value in chunk:
            for exponent,pair in PAIRS:
                target,loops=G.step_match(key,v,pair,edges,completed)
                loopkey=tuple(loops)
                if loopkey not in factors:
                    p=G.factor_loops(loops).d;factors[loopkey]=quotient(p) if merge_meridians else p
                factor=factors[loopkey];dst=new.setdefault(target,{})
                for (e,a,b,d),c in value.items():
                    for (ee,aa,bb,dd),cc in factor.items():
                        mon=(e+ee+exponent,a+aa,b+bb,d+dd)
                        dst[mon]=dst.get(mon,0)+c*cc
        return new
    with ProcessMap('frontier',step,key={'spec':digest(spec),'domain':domain}) as mapper:
        for index in range(start,len(order)):
            v=order[index]
            if mapper.pool is None:
                new=step((v,done,states.items()))
            else:
                iterator=iter(states.items());size=max(1,(len(states)+width('frontier')*4-1)//(width('frontier')*4))
                def batches():
                    while True:
                        chunk=list(islice(iterator,size))
                        if not chunk:return
                        yield v,done,chunk
                new={}
                for _,part in mapper.results(batches()):
                    poly=dst=None
                    for key,poly in part.items():
                        dst=new.setdefault(key,{})
                        for m,c in poly.items():dst[m]=dst.get(m,0)+c
                    del part,poly,dst
                del iterator
            # Release the old frontier before normalization and serialization.
            states=new;del new
            empty=[];zeros=[];poly=None
            for key,poly in states.items():
                zeros=[]
                for m,c in poly.items():
                    if prime:c%=prime;poly[m]=c
                    if not c:zeros.append(m)
                for m in zeros:del poly[m]
                if not poly:empty.append(key)
            for key in empty:del states[key]
            del empty,zeros,poly
            done.add(v);peak=max(peak,len(states));terms=sum(map(len,states.values()))
            guarded=max_states is not None and len(states)>max_states
            if (index+1)%checkpoint_every==0 or index+1==len(order) or guarded:
                save_start=time.monotonic()
                if store:save_frontier(store,task,index+1,peak,states)
                report('kernel_checkpoint',task=task,layer=index+1,total_layers=len(order),states=len(states),terms=terms,
                       guarded=guarded,checkpoint_seconds=time.monotonic()-save_start)
            if guarded:raise RuntimeError('explicit Laurent state guard; frontier saved')
    if set(states)-{()}:raise ValueError('unclosed frontier')
    factor=decode(spec['factor']);loops=G.factor_loops(spec['loops']).d
    if merge_meridians:factor=quotient(factor);loops=quotient(loops)
    answer=multiply(multiply(states.get((),{}),factor,prime),loops,prime)
    stats={'peak_states':peak,'final_terms':len(answer),'layers':len(order),'symbolic_A':True,
           'prime':prime,'version':VERSION,'merge_meridians':merge_meridians}
    if store:store.put(task,'result',0,{'polynomial':encode(answer),'stats':stats})
    report('kernel_completed',task=task,**stats)
    return answer,stats


def migrate_frontier(store,source_task,target_task,spec,prime=None):
    from checkpoint_retention import checkpoint_write
    with checkpoint_write(store,source_task):
        return _migrate_frontier(store,source_task,target_task,spec,prime)


def _migrate_frontier(store,source_task,target_task,spec,prime=None):
    """Explicit exact v2->v3 quotient, preserving old records and topology."""
    domain=store.get(source_task,'coefficient_domain',0)
    if not domain or domain['engine']!='u-laurent-v2.0.0' or domain['prime']!=prime:
        raise ValueError('incompatible historical coefficient domain')
    source=store.get(source_task,'input',0)
    oldspec=store.get(source['compilation'],'diagram',0)
    for key in ('edges','order','loops','factor'):
        if oldspec[key]!=spec[key]:raise ValueError('migration topology/order mismatch')
    slots=store.slots(source_task,'laurent_frontier')
    if not slots:raise ValueError('no complete historical checkpoint')
    layer=max(map(int,slots));saved=store.get(source_task,'laurent_frontier',layer);states={}
    chunks=frontier_chunks(store,source_task,saved) if 'schema' in saved else saved['states']
    if 'schema' not in saved:chunks=[chunks]
    count=0;termcount=0
    for chunk in chunks:
        count+=1
        for key,rows in chunk:
            key=tuple(tuple(e) for e in key);poly=states.setdefault(key,{})
            for e,a,b,d,c in rows:
                m=(e,a+b,0,d);poly[m]=poly.get(m,0)+c;termcount+=1
    if termcount!=saved.get('term_count',termcount) or count!=saved.get('chunk_count',count):raise ValueError('invalid historical checkpoint counts')
    for key in list(states):
        states[key]={m:(c%prime if prime else c) for m,c in states[key].items() if (c%prime if prime else c)}
        if not states[key]:del states[key]
    from checkpoint_retention import pin_checkpoint
    pin_checkpoint(store,source_task,'laurent_frontier',layer,'longitude coefficient quotient migration')
    store.put(target_task,'coefficient_domain',0,{'diagram':digest(spec),'prime':prime,'engine':VERSION,'merge_meridians':True})
    def provenance(manifest):
        store.put(target_task,'migration',layer,{'source_task':source_task,'source_frontier_sha256':digest(saved),
                  'target_frontier_sha256':digest(manifest),'exact_coefficient_ring_quotient':True,
                  'geometric_identification_remains_input':True})
    save_frontier(store,target_task,layer,saved['peak'],states,before_publish=provenance)
    return layer
