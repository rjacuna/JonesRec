"""Compact immutable frontiers for the exact packed Laurent evaluator.

Completed states reference a shared read-only polynomial pool. Checkpoints
store the pool separately from compact boundary keys, with a commit last.
The old tuple representation can be imported only with a pinned source check.
"""
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from types import MappingProxyType
import hashlib,time
import compact_boundary as C
import packed_polynomial_burden as K
from skein_store import digest,canonical
from checkpoint_retention import checkpoint_writer,publish_checkpoint,pin_checkpoint

SCHEMA='compact-packed-preparation-v1'
REPRESENTATION='compact-boundary-v1'


@dataclass(frozen=True)
class Frontier:
    boundary: tuple
    states: object
    polynomials: tuple
    digit_capacity: int
    bins: int
    pool_bins: int


def _owned(boundary,states,pool):
    """Freeze newly owned mappings without making a second large copy."""
    counts=Counter(states.values());capacity=bins=pool_bins=0
    frozen=[]
    for ident,p in enumerate(pool):
        size=len(p);pool_bins+=size;bins+=counts[ident]*size
        capacity+=counts[ident]*sum((abs(z).bit_length()+bits-1)//bits for a,z,bits,bound in p.values())
        frozen.append(MappingProxyType(p))
    return Frontier(tuple(boundary),MappingProxyType(states),tuple(frozen),capacity,bins,pool_bins)


def initial():return _owned((),{b'':0},[{(0,0):(0,1,32,1)}])


def from_legacy(states,boundary):
    ids={};pool=[];encoded={}
    for key,p in sorted(states.items()):
        code=C.encode(key,boundary);f=tuple(sorted((m,v[:3]) for m,v in p.items()))
        if code in encoded:raise ValueError('duplicate compact boundary')
        if f not in ids:ids[f]=len(pool);pool.append(dict(p))
        encoded[code]=ids[f]
    return _owned(boundary,encoded,pool)


def to_legacy(frontier):
    return {C.decode(key,frontier.boundary):dict(frontier.polynomials[ident])
            for key,ident in frontier.states.items()}


def step(frontier,plan):
    if frontier.boundary!=plan.boundary:raise ValueError('compact boundary/plan mismatch')
    groups={};factors={};prep=0
    for code,ident in sorted(frontier.states.items()):
        for which,exponent in enumerate((-1,1)):
            target,loops=C.transition(code,plan,which)
            if loops not in factors:factors[loops]=K.B.quotient(K.B.G.factor_loops(loops).d)
            for (a,b,c,d),coefficient in factors[loops].items():
                label=target,ident,(a+exponent,b,c,d)
                groups[label]=groups.get(label,0)+coefficient;prep+=1
    new={};updates=0
    for (target,ident,shift),coefficient in groups.items():
        if coefficient:updates+=K.add_shift(new.setdefault(target,{}),frontier.polynomials[ident],shift,coefficient)
    states={};ids={};pool=[]
    for key,p in new.items():
        if not p:continue
        signature=tuple(sorted((m,v[:3]) for m,v in p.items()))
        if signature not in ids:ids[signature]=len(pool);pool.append(p)
        states[key]=ids[signature]
    result=_owned(plan.next_boundary,states,pool)
    return result,{'packed_updates':updates,'template_updates':prep,'states':len(frontier.states),
                   'unique_polynomials':len(frontier.polynomials),'packed_bins':result.bins,
                   'stored_polynomials':len(pool),'stored_bins':result.pool_bins}


def plans(spec):
    edges=K.B.U.edges_of(spec);done=set();result=[]
    for v in spec['order']:result.append(C.make_plan(edges,done,v));done.add(v)
    return tuple(result)


def _chunks(store,task,kind,records):
    hashes=[];pending=[];size=2
    def flush():
        nonlocal pending,size
        if pending:
            sha=digest(pending);store.put(task,kind,sha,pending);hashes.append(sha);pending=[];size=2
    for record in records:
        length=len(canonical(record))
        if length>4*1024*1024:raise ValueError('compact fragment exceeds checkpoint limit')
        if size+length>4*1024*1024:flush()
        pending.append(record);size+=length
    flush();return hashes


@checkpoint_writer
def save(store,task,layer,frontier,metadata):
    def polynomial_records():
        for ident,p in enumerate(frontier.polynomials):
            rows=[]
            for (x,y),(a,z,bits,bound) in sorted(p.items()):
                rows.append([x,y,a,hex(z),bits,bound])
                if len(rows)==256:yield [ident,rows];rows=[]
            if rows:yield [ident,rows]
    with store.batch() as writer:
        polynomial_chunks=_chunks(writer,task,'compact_polynomial_piece',polynomial_records())
        state_chunks=_chunks(writer,task,'compact_state_piece',([key.hex(),ident] for key,ident in sorted(frontier.states.items())))
        commit=dict(metadata,representation=REPRESENTATION,layer=layer,boundary=list(frontier.boundary),
                    polynomial_chunks=polynomial_chunks,state_chunks=state_chunks,states=len(frontier.states),
                    polynomials=len(frontier.polynomials),bins=frontier.bins,pool_bins=frontier.pool_bins)
    publish_checkpoint(store,task,'packed_commit',layer,commit)
    return commit


def load(store,task,commit):
    if commit.get('representation')!=REPRESENTATION:raise ValueError('not a compact checkpoint')
    if 'chunks' in commit:raise ValueError('legacy chunks mixed into compact checkpoint')
    def records(kind,hashes):
        for sha in hashes:
            piece=store.get(task,kind,sha)
            if piece is None or digest(piece)!=sha:raise ValueError('corrupt compact checkpoint piece')
            yield from piece
    pool={}
    for ident,rows in records('compact_polynomial_piece',commit['polynomial_chunks']):
        if type(ident) is not int or ident<0:raise ValueError('invalid polynomial ID')
        p=pool.setdefault(ident,{})
        for x,y,a,z,bits,bound in rows:
            z=int(z,16)
            if (x,y) in p or not z or bits<2 or not 0<bound<(1<<(bits-1)):
                raise ValueError('invalid compact polynomial bin')
            p[x,y]=a,z,bits,bound
    if sorted(pool)!=list(range(commit['polynomials'])):raise ValueError('compact pool IDs mismatch')
    boundary=tuple(commit['boundary'])
    if boundary!=tuple(sorted(set(boundary))):raise ValueError('invalid layer boundary')
    states={}
    for text,ident in records('compact_state_piece',commit['state_chunks']):
        code=bytes.fromhex(text)
        try:
            if C.pack(C.pairs(code,len(boundary)))!=code:raise ValueError('noncanonical compact key')
        except (IndexError,TypeError) as error:raise ValueError('corrupt compact boundary key') from error
        if code in states or type(ident) is not int or ident not in pool:raise ValueError('invalid compact state ID')
        states[code]=ident
    if set(states.values())!=set(pool):raise ValueError('unreferenced compact polynomial')
    frontier=_owned(boundary,states,[pool[i] for i in range(len(pool))])
    if len(states)!=commit['states'] or frontier.bins!=commit['bins'] or frontier.pool_bins!=commit['pool_bins']:
        raise ValueError('compact checkpoint counts disagree')
    return frontier


def task_identity(spec,sources,legacy_task=None):
    design={'spec':spec,'sources':sources}
    if legacy_task is not None:design['legacy_parent']=legacy_task
    return SCHEMA+'-'+digest(design)


@checkpoint_writer
def _migrate(store,task,old_task,spec,sources):
    """Import a legacy frontier without silently accepting changed algorithms."""
    import prepare_packed_legacy as L
    old=store.get(old_task,'input',0)
    if old is None or old.get('schema')!=L.SCHEMA or digest(old.get('spec'))!=digest(spec):
        raise ValueError('legacy input mismatch')
    if old_task!=L.SCHEMA+'-'+digest({'spec':spec,'sources':old['sources']}):
        raise ValueError('legacy task identity mismatch')
    legacy_hash=hashlib.sha256(Path(L.__file__).read_bytes()).hexdigest()
    for name,sha in old['sources'].items():
        allowed={legacy_hash,sources.get(name)} if name=='prepare_packed.py' else {sources.get(name)}
        if sha not in allowed:raise ValueError('legacy source is not the preserved implementation: '+name)
    commits=sorted(map(int,store.slots(old_task,'packed_commit')))
    if not commits:raise ValueError('no legacy checkpoint to import')
    prior=store.get(task,'compact_migration',0)
    layer=prior['legacy_layer'] if prior is not None else commits[-1]
    meta=store.get(old_task,'packed_commit',layer)
    if prior is not None and digest(meta)!=prior['legacy_commit_sha256']:
        raise ValueError('pinned legacy checkpoint changed')
    if not 0<=layer<=len(spec['order']):raise ValueError('invalid legacy checkpoint layer')
    old_states=L.load(store,old_task,meta)
    boundary=C.boundary(K.B.U.edges_of(spec),set(spec['order'][:layer]))
    frontier=from_legacy(old_states,boundary)
    if {k:K.unpack(p) for k,p in to_legacy(frontier).items()}!={k:K.unpack(p) for k,p in old_states.items()}:
        raise ValueError('legacy frontier did not round-trip')
    proof={'schema':'exact-compact-frontier-import-v1','legacy_task':old_task,
           'legacy_commit_sha256':digest(meta),'legacy_layer':layer,
           'preserved_legacy_source_sha256':legacy_hash,'exact_round_trip':True}
    store.put(task,'compact_migration',0,proof)
    pin_checkpoint(store,old_task,'packed_commit',layer,'compact frontier migration')
    save(store,task,layer,frontier,{k:meta[k] for k in ['trace','peak_digit_capacity','packed_updates','template_updates','caps']})


def evaluate(spec,store,*,initial_slots=2_000_000,initial_updates=75_000_000,
             checkpoint_interval=20,progress=None,sources=None,legacy_task=None):
    with store.session():
        return _evaluate(spec,store,initial_slots=initial_slots,initial_updates=initial_updates,
            checkpoint_interval=checkpoint_interval,progress=progress,sources=sources,legacy_task=legacy_task)


def _evaluate(spec,store,*,initial_slots=2_000_000,initial_updates=75_000_000,
              checkpoint_interval=20,progress=None,sources=None,legacy_task=None):
    import prepare_shared as P
    if min(initial_slots,initial_updates,checkpoint_interval)<1:raise ValueError('positive budgets required')
    sources=P.source_identity() if sources is None else sources
    if P.source_identity()!=sources:raise RuntimeError('source tree changed before preparation')
    task=task_identity(spec,sources,legacy_task)
    with store.batch() as writer:
        for name,sha in sources.items():
            value={'source':(Path(__file__).resolve().parent/name).read_text()}
            preserved=store.get('preparation-sources','python',sha)
            if preserved is None: writer.put('preparation-sources','python',sha,value)
            elif preserved != value: raise ValueError('preserved preparation source differs: '+name)
    store.put(task,'input',0,{'schema':SCHEMA,'spec':spec,'sources':sources,'kernel':'packed-polynomial-sharing',
                            'representation':REPRESENTATION,'legacy_parent':legacy_task})
    result=store.get(task,'result',0)
    if result:return K.B.U.decode(result['polynomial']),result
    edges=K.B.U.edges_of(spec)
    if sorted(spec['order'])!=sorted({v for v,h in edges}):raise ValueError('invalid crossing order')
    compiled=plans(spec);frontier=initial();layer=0;trace=[];work=prep=0;peak=1
    caps={'slots':initial_slots,'updates':initial_updates}
    if legacy_task is not None and not store.slots(task,'packed_commit'):
        _migrate(store,task,legacy_task,spec,sources)
    commits=sorted(map(int,store.slots(task,'packed_commit')))
    if commits:
        layer=commits[-1];meta=store.get(task,'packed_commit',layer);frontier=load(store,task,meta)
        if not 0<=layer<=len(compiled):raise ValueError('invalid compact checkpoint layer')
        if frontier.boundary!=C.boundary(edges,set(spec['order'][:layer])):raise ValueError('checkpoint boundary differs from input')
        trace=meta['trace'];peak=meta['peak_digit_capacity'];work=meta['packed_updates'];prep=meta['template_updates']
        caps={k:max(caps[k],meta['caps'][k]) for k in caps}
    started=time.monotonic()
    def report(event,**values):
        record={'event':event,'layer':layer,'work_task':task,**values}
        store.event(task,'preparation_attempt',**record)
        if progress:progress(record)
    report('resumed' if layer else 'started',crossings=len(compiled),representation=REPRESENTATION)
    for plan in compiled[layer:]:
        old=frontier.digit_capacity;frontier,row=step(frontier,plan);layer+=1
        live=old+frontier.digit_capacity;peak=max(peak,live);work+=row['packed_updates'];prep+=row['template_updates']
        trace.append(dict(row,layer=layer,digit_capacity=live))
        for metric,observed in [('slots',live),('updates',work+prep)]:
            if observed>caps[metric]:
                previous=caps[metric]
                while observed>caps[metric]:caps[metric]*=2
                report('cap_increased',metric=metric,previous=previous,cap=caps[metric],observed=observed)
        if layer%checkpoint_interval==0 or layer==len(compiled):
            save(store,task,layer,frontier,{'trace':trace,'peak_digit_capacity':peak,
                 'packed_updates':work,'template_updates':prep,'caps':caps})
            report('checkpoint',packed_bins=frontier.bins,stored_bins=frontier.pool_bins,updates=work+prep)
    if set(frontier.states)-{b''}:raise ValueError('unclosed compact frontier')
    out=K.unpack(frontier.polynomials[frontier.states[b'']]) if frontier.states else {};final_updates=0
    for factor in [K.B.quotient(K.B.U.decode(spec['factor'])),K.B.quotient(K.B.G.factor_loops(spec['loops']).d)]:
        final_updates+=len(out)*len(factor);out=K.B.U.multiply(out,factor)
    if P.source_identity()!=sources:raise RuntimeError('source tree changed during preparation')
    result={'schema':SCHEMA,'task':task,'spec_sha256':digest(spec),'source_sha256':digest(sources),
            'kernel':'packed-polynomial-sharing','representation':REPRESENTATION,'polynomial':K.B.U.encode(out),'trace':trace,
            'packed_updates':work,'template_updates':prep,'final_scalar_updates':final_updates,
            'peak_digit_capacity':peak,'counter_units':'packed integer bin applications; template integer additions; final scalar applications',
            'matrices_computed':False,'annihilation_started':False}
    if legacy_task is not None:result['migration']=store.get(task,'compact_migration',0)
    store.put(task,'result',0,result)
    report('completed',packed_updates=work,template_updates=prep,terms=len(out),seconds=time.monotonic()-started)
    return out,result
