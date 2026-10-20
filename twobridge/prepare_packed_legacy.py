"""Immutable, recoverable packed Laurent preparation with adaptive budgets."""
from pathlib import Path
import time
import packed_polynomial_burden as K
import prepare_shared as P
from skein_store import digest, canonical
from checkpoint_retention import checkpoint_writer,publish_checkpoint

SCHEMA='packed-shared-preparation-v1'


@checkpoint_writer
def save(store,task,layer,states,metadata):
    chunks=[];pending=[];size=2;bins=0
    def flush():
        nonlocal pending,size
        if pending:
            sha=digest(pending);store.put(task,'packed_piece',sha,pending)
            chunks.append(sha);pending=[];size=2
    for key,p in sorted(states.items()):
        # Pieces may split a state, bounding every SQLite payload.
        rows=[]
        for (x,y),(a,value,bits,bound) in sorted(p.items()):
            rows.append([x,y,a,hex(value),bits,bound]);bins+=1
            if len(rows)==256:
                record=[key,rows];length=len(canonical(record));
                if length>4*1024*1024:raise ValueError('one packed fragment exceeds checkpoint limit')
                if size+length>4*1024*1024:flush()
                pending.append(record);size+=length;rows=[]
        if rows:
            record=[key,rows];length=len(canonical(record))
            if length>4*1024*1024:raise ValueError('one packed fragment exceeds checkpoint limit')
            if size+length>4*1024*1024:flush()
            pending.append(record);size+=length
    flush()
    commit=dict(metadata,layer=layer,chunks=chunks,states=len(states),bins=bins)
    publish_checkpoint(store,task,'packed_commit',layer,commit)
    return commit


def load(store,task,commit):
    states={};bins=0
    for sha in commit['chunks']:
        piece=store.get(task,'packed_piece',sha)
        if piece is None or digest(piece)!=sha:raise ValueError('corrupt packed checkpoint piece')
        for key,rows in piece:
            target=states.setdefault(tuple(map(tuple,key)),{})
            for x,y,a,value,bits,bound in rows:
                if (x,y) in target:raise ValueError('duplicate packed bin')
                value=int(value,16)
                if not value or bits<2 or not 0<bound<(1<<(bits-1)):
                    raise ValueError('invalid packed coefficient bound')
                target[x,y]=(a,value,bits,bound);bins+=1
    if len(states)!=commit['states'] or bins!=commit['bins']:
        raise ValueError('packed checkpoint counts disagree')
    return states


def capacity(states):
    return sum((abs(value).bit_length()+bits-1)//bits
               for p in states.values() for a,value,bits,bound in p.values())


def evaluate(spec,store,*,initial_slots=2_000_000,initial_updates=75_000_000,
             checkpoint_interval=20,progress=None,sources=None):
    if min(initial_slots,initial_updates,checkpoint_interval)<1:raise ValueError('positive budgets required')
    sources=P.source_identity() if sources is None else sources
    if P.source_identity()!=sources:raise RuntimeError('source tree changed before preparation')
    task=SCHEMA+'-'+digest({'spec':spec,'sources':sources})
    for name,sha in sources.items():
        store.put('preparation-sources','python',sha,{'source':(Path(__file__).resolve().parent/name).read_text()})
    store.put(task,'input',0,{'schema':SCHEMA,'spec':spec,'sources':sources,'kernel':'packed-polynomial-sharing'})
    result=store.get(task,'result',0)
    if result:return K.B.U.decode(result['polynomial']),result
    edges=K.B.U.edges_of(spec)
    if sorted(spec['order'])!=sorted({v for v,h in edges}):raise ValueError('invalid crossing order')
    states={():{(0,0):(0,1,32,1)}};layer=0;trace=[];caps={'slots':initial_slots,'updates':initial_updates};peak=1;work=prep=0
    commits=sorted(map(int,store.slots(task,'packed_commit')))
    if commits:
        layer=commits[-1];meta=store.get(task,'packed_commit',layer);states=load(store,task,meta)
        trace=meta['trace'];peak=meta['peak_digit_capacity'];work=meta['packed_updates'];prep=meta['template_updates']
        caps={k:max(caps[k],meta['caps'][k]) for k in caps}
    done=set(spec['order'][:layer]);started=time.monotonic()
    def report(event,**values):
        record={'event':event,'layer':layer,'work_task':task,**values}
        store.event(task,'preparation_attempt',**record)
        if progress:progress(record)
    report('resumed' if layer else 'started',crossings=len(spec['order']))
    for v in spec['order'][layer:]:
        old=capacity(states);states,row=K.step(states,v,edges,done);layer+=1;done.add(v)
        live=old+capacity(states);peak=max(peak,live);work+=row['packed_updates'];prep+=row['template_updates']
        trace.append(dict(row,layer=layer,digit_capacity=live))
        for metric,observed in [('slots',live),('updates',work+prep)]:
            if observed>caps[metric]:
                previous=caps[metric]
                while observed>caps[metric]:caps[metric]*=2
                report('cap_increased',metric=metric,previous=previous,cap=caps[metric],observed=observed)
        if layer%checkpoint_interval==0 or layer==len(spec['order']):
            save(store,task,layer,states,{'trace':trace,'peak_digit_capacity':peak,
                 'packed_updates':work,'template_updates':prep,'caps':caps})
            report('checkpoint',packed_bins=sum(map(len,states.values())),updates=work+prep)
    if set(states)-{()}:raise ValueError('unclosed frontier')
    out=K.unpack(states.get((),{}));final_updates=0
    for factor in [K.B.quotient(K.B.U.decode(spec['factor'])),K.B.quotient(K.B.G.factor_loops(spec['loops']).d)]:
        final_updates+=len(out)*len(factor);out=K.B.U.multiply(out,factor)
    if P.source_identity()!=sources:raise RuntimeError('source tree changed during preparation')
    result={'schema':SCHEMA,'task':task,'spec_sha256':digest(spec),'source_sha256':digest(sources),
            'kernel':'packed-polynomial-sharing','polynomial':K.B.U.encode(out),'trace':trace,
            'packed_updates':work,'template_updates':prep,'final_scalar_updates':final_updates,
            'peak_digit_capacity':peak,'counter_units':'packed integer bin applications; template integer additions; final scalar applications',
            'matrices_computed':False,'annihilation_started':False}
    store.put(task,'result',0,result)
    report('completed',packed_updates=work,template_updates=prep,terms=len(out),seconds=time.monotonic()-started)
    return out,result
