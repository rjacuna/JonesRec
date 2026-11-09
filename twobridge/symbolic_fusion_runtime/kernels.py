"""Exact destination-owned event kernels; one persistent, bounded worker pool."""
import hashlib,time,os,signal
import checkpoints as CP
from concurrent.futures import TimeoutError
from concurrent.futures import ProcessPoolExecutor
import multiprocessing
from collections import defaultdict
import generic as G
import tuple_indices as TI
from generic import F,L,ZERO,label
from checkpoints import encode_fraction,decode_fraction,canonical,Results
from resources import memory_snapshot

def transitions(colors,state,event,reverse=False):
    kind,args=TI.event_layout(colors,event,reverse)
    if kind=='crossing':
        k,s=args;a,b=colors[k-1:k+1]
        old,x,y=TI.crossing_context(colors,state,k)
        if k==1:yield state,G.twist(a,b,old,s);return
        for (i,j),co in G.exchange(x,a,b,y,s).items():
            if i==old:yield TI.replace(state,k-2,j),co
    elif kind=='cup':
        p=args[0];one=label(1)
        if p==0:yield TI.cup_head(colors,state,ZERO),F(1)
        else:
            x=TI.previous(colors,state,p)
            for i in G.channels(x,one):yield TI.cup_insert(state,p,i,x),G.recouple(one,one,ZERO,x,x,i)
    elif kind=='cap':
        p=args[0];a=colors[p]
        if a!=colors[p+1]:raise ValueError('cap colors differ')
        x,i,y=TI.cap_context(colors,state,p)
        if p==0:
            if i==ZERO:yield TI.cap_remove(colors,state,p),G.delta(a).value()
        else:
            if y==x:yield TI.cap_remove(colors,state,p),G.recouple(x,a,i,a,x,ZERO)*G.delta(a).value()
    else:raise ValueError(kind)

def next_colors(colors,event,reverse=False):
    kind,args=TI.event_layout(colors,event,reverse)
    return TI.next_colors(colors,kind,args[0],label(1))

def cleared_sum(products):
    """Clear polynomial denominators only inside one destination dot product."""
    numerator=G.P.zero();denominator=G.P.one()
    for value,co in products:
        n=value.numerator()*co.numerator();d=value.denominator()*co.denominator()
        common=denominator.lcm(d)
        numerator=numerator*(common//denominator)+n*(common//d);denominator=common
    return F(numerator)/F(denominator)

def ordinary_sum(products):
    result=F(0)
    for v,c in products:result+=v*c
    return result

def _task(payload):
    seq,rows,encoded,mode=payload
    values={i:decode_fraction(c) for i,c in encoded.items()};out=[]
    fn=cleared_sum if mode=='cleared' else ordinary_sum
    for target,terms in rows:
        if CP.STOP:raise SystemExit(75)
        result=fn((values[i],values[j]) for i,j in terms)
        if result:out.append(([list(l) for l in target],encode_fraction(result)))
    return seq,out

class EventPool:
    def __init__(self,workers=1,threshold=4096,mode='ordinary',reserve_bytes=2*2**30,partition='destination',cache=None,transport='structural',parallel_stage='all'):
        if workers<1:raise ValueError('workers must be positive')
        if mode not in ('ordinary','cleared'):raise ValueError('unknown arithmetic mode')
        self.workers=workers;self.threshold=threshold;self.mode=mode;self.reserve=reserve_bytes
        self.pool=None;self.events=[];self.partition=partition
        if partition not in ('destination','source'):raise ValueError('unknown partition')
        if partition=='source' and mode!='ordinary':raise ValueError('source partition requires ordinary arithmetic')
        self.cache=cache;self.cache_hits=0;self.transport=transport;self.parallel_stage=parallel_stage
        if parallel_stage not in ('all','fuse','crossing'):raise ValueError('unknown parallel stage')
        if transport not in ('structural','native'):raise ValueError('unknown transport')
        if transport=='native' and (cache is not None or mode!='ordinary'):raise ValueError('native private-pipe transport requires no task cache and ordinary arithmetic')
    def close(self):
        if self.pool:
            if CP.STOP:
                import psutil
                children=psutil.Process().children(recursive=True)
                for process in children:
                    try:process.send_signal(signal.SIGTERM)
                    except psutil.Error:pass
                self.pool.shutdown(wait=False,cancel_futures=True)
                deadline=time.monotonic()+10
                while time.monotonic()<deadline:
                    alive=[]
                    for process in children:
                        try:
                            if process.is_running() and process.status()!=psutil.STATUS_ZOMBIE:alive.append(process)
                        except psutil.Error:pass
                    if not alive:break
                    time.sleep(.05)
                for process in children:
                    try:
                        if process.is_running() and process.status()!=psutil.STATUS_ZOMBIE:process.kill()
                    except psutil.Error:pass
                self.pool.shutdown(wait=True,cancel_futures=True)
            else:self.pool.shutdown(wait=True,cancel_futures=True)
            self.pool=None
    def kill_pool(self):
        if self.pool is None:return
        if hasattr(self.pool,'kill_workers'):self.pool.kill_workers()
        else:
            import psutil
            for process in psutil.Process().children(recursive=True):
                try:process.kill()
                except psutil.Error:pass
            self.pool.shutdown(wait=True,cancel_futures=True)
    def wait_future(self,future):
        stopped_at=None
        while True:
            if memory_snapshot()['available_bytes'] < self.reserve:
                CP.STOP=True;CP.REQUEST=True
            if CP.STOP and stopped_at is None:
                stopped_at=time.monotonic()
                import psutil
                for process in psutil.Process().children(recursive=True):
                    try:process.send_signal(signal.SIGTERM)
                    except psutil.Error:pass
            if stopped_at is not None and time.monotonic()-stopped_at>10:
                self.kill_pool();self.pool=None
                raise SystemExit(75)
            try:return future.result(timeout=.2)
            except TimeoutError:
                if future.done():
                    CP.STOP=True;CP.REQUEST=True
                    raise
            except BaseException:
                # Worker pressure/failure must also stop siblings; otherwise
                # shutdown could wait for an entire unrelated expensive half.
                CP.STOP=True;CP.REQUEST=True
                import psutil
                for process in psutil.Process().children(recursive=True):
                    try:process.send_signal(signal.SIGTERM)
                    except psutil.Error:pass
                raise

    def step(self,colors,values,event,reverse=False):
        start=time.perf_counter()
        if self.parallel_stage=='fuse' or (self.parallel_stage=='crossing' and event[0]!='crossing'):
            return G.serial_step(colors,values,event,reverse)
        # Tiny events use the proven serial path; no topology/IPC cost.
        if self.mode=='ordinary' and (self.workers==1 or len(values)<self.threshold):return G.serial_step(colors,values,event,reverse)
        if self.transport=='native' and self.workers>1 and len(values)>=self.threshold:
            from native_transport import step
            return step(self,colors,values,event,reverse)
        if self.partition=='source' and self.workers>1 and len(values)>=self.threshold and memory_snapshot()['available_bytes']>2*self.reserve:
            return source_step(self,colors,values,event,reverse,start)
        groups=defaultdict(list)
        for state,value in values.items():
            for target,co in transitions(colors,state,event,reverse):
                if co:groups[target].append((value,co))
        topology=time.perf_counter()-start
        if not groups:return next_colors(colors,event,reverse),{}
        parallel=self.workers>1 and len(values)>=self.threshold and memory_snapshot()['available_bytes']>self.reserve*2
        fn=cleared_sum if self.mode=='cleared' else ordinary_sum
        if not parallel:out={s:fn(terms) for s,terms in groups.items()};out={s:c for s,c in out.items() if c}
        else:
            if self.pool is None:self.pool=ProcessPoolExecutor(self.workers,mp_context=multiprocessing.get_context('spawn'))
            bins=[[] for _ in range(min(len(groups),self.workers*2))];loads=[0]*len(bins)
            for state,terms in sorted(groups.items(),key=lambda item:-len(item[1])):
                i=min(range(len(loads)),key=loads.__getitem__);bins[i].append((state,terms));loads[i]+=len(terms)
            def tasks():
                for seq,rows in enumerate(bins):
                    encoded={};ids={};packed=[]
                    for target,terms in rows:
                        links=[]
                        for v,c in terms:
                            pair=[]
                            for item in (v,c):
                                # Hashing a field element is itself expensive. Object
                                # identity safely shares live coefficients within a task.
                                key=id(item)
                                if key not in ids:
                                    ids[key]=len(ids);encoded[ids[key]]=encode_fraction(item)
                                pair.append(ids[key])
                            links.append(pair)
                        packed.append((tuple(tuple(v) for v in target),links))
                    yield seq,packed,encoded,self.mode
            out={};seen=set()
            # At most 2*workers tasks; no unbounded submission or nested pools.
            for seq,rows in self.cached_map(_task,tasks()):
                if seq in seen:raise ValueError('duplicate task completion')
                seen.add(seq)
                for state,co in rows:
                    state=tuple(L(*v) for v in state)
                    if state in out:raise ValueError('overlapping destination ownership')
                    out[state]=decode_fraction(co)
            if len(seen)!=len(bins):raise ValueError('incomplete event')
        self.events.append({'input_states':len(values),'output_states':len(out),'topology_seconds':topology,'total_seconds':time.perf_counter()-start,'parallel':parallel,'mode':self.mode})
        return next_colors(colors,event,reverse),out

def _recouple_task(payload, observer=None):
    index,prefix,suffix,encoded,colors,p,n=payload
    prefix=tuple(L(*v) for v in prefix);suffix=tuple(L(*v) for v in suffix);colors=tuple(L(*v) for v in colors)
    group={tuple(L(*v) for v in s):decode_fraction(c) for s,c in encoded}
    layout=TI.BlockLayout(colors,p,n);peak=len(group)
    if observer is not None:
        observer({"kind":"block", "colors":colors, "position":p, "length":n, "block":layout.block})
    for stage in range(n-1):
        new={}
        for local,value in group.items():
            u,prev,old,following,terminal=layout.parameters(prefix,local,suffix,stage)
            for e in G.intersect(prev,following,u,terminal):
                c=G.recouple(u,prev,old,following,terminal,e)
                if observer is not None:
                    observer({"kind":"recoupling", "stage":stage,
                              "source":layout.join(prefix,local,suffix),
                              "target":layout.join(prefix,TI.replace(local,stage,e),suffix),
                              "arguments":(u,prev,old,following,terminal,e),
                              "coefficient":c, "input":value, "contribution":value*c})
                if c:
                    target=TI.replace(local,stage,e);new[target]=new.get(target,F(0))+value*c
        group={s:c for s,c in new.items() if c};peak=max(peak,len(group))
    return index,[[[list(v) for v in layout.join(prefix,s,suffix)],encode_fraction(c)] for s,c in group.items()],peak

def fuse_groups(self,colors,entries,p,n,start=0,observer=None):
    """Stream recoupling groups; observer enables exact serial contribution tracing."""
    if self.transport=='native' and observer is None:
        from native_transport import fuse_groups as native_fuse
        yield from native_fuse(self,colors,entries,p,n,start);return
    def tasks():
        for index in range(start,len(entries)):
            (prefix,suffix),group=entries[index]
            yield (index,[list(v) for v in prefix],[list(v) for v in suffix],[[[list(v) for v in s],encode_fraction(c)] for s,c in group.items()],[list(v) for v in colors],p,n)
    parallel=observer is None and self.workers>1 and sum(len(g) for _,g in entries[start:])>=self.threshold and memory_snapshot()['available_bytes']>2*self.reserve
    if parallel:
        if self.pool is None:self.pool=ProcessPoolExecutor(self.workers,mp_context=multiprocessing.get_context('spawn'))
        answers=self.cached_map(_recouple_task,tasks())
    else:answers=(_recouple_task(payload, observer=observer) for payload in tasks())
    for index,rows,peak in answers:
        yield index,{tuple(L(*v) for v in s):decode_fraction(c) for s,c in rows},peak
EventPool.fuse_groups=fuse_groups


def cached_map(self,fn,tasks):
    """Bounded in-flight task records, durably reusable across event retries."""
    from collections import deque
    pending=deque();iterator=iter(tasks);exhausted=False
    while pending or not exhausted:
        while not exhausted and len(pending)<2*self.workers:
            try:job=next(iterator)
            except StopIteration:exhausted=True;break
            key=hashlib.sha256(canonical([fn.__name__,job])).hexdigest()+'.json' if self.cache else None
            if self.cache and (self.cache.path/(key+'.receipt.json')).exists():
                answer=self.cache.load(key);self.cache_hits+=1;pending.append((key,None,answer))
            else:pending.append((key,self.pool.submit(fn,job),None))
        if not pending:break
        key,future,answer=pending.popleft()
        if future is not None:
            answer=self.wait_future(future)
            if self.cache:
                self.cache.save(key,answer);self.cache.prune_recomputable_cache()
        yield answer
EventPool.cached_map=cached_map


def _source_task(payload):
    colors,encoded,event,reverse=payload
    colors=tuple(L(*v) for v in colors)
    values={tuple(L(*v) for v in state):decode_fraction(c) for state,c in encoded}
    rc,out=G.serial_step(colors,values,event,reverse)
    return [[list(v) for v in rc],[[[list(v) for v in s],encode_fraction(c)] for s,c in out.items()]]

def source_step(self,colors,values,event,reverse,start):
    if self.pool is None:self.pool=ProcessPoolExecutor(self.workers,mp_context=multiprocessing.get_context('spawn'))
    chunk=max(1,(len(values)+2*self.workers-1)//(2*self.workers));rows=list(values.items())
    def tasks():
        for i in range(0,len(rows),chunk):
            yield [list(v) for v in colors],[[[list(v) for v in s],encode_fraction(c)] for s,c in rows[i:i+chunk]],event,reverse
    expected=next_colors(colors,event,reverse);out={}
    for rc,terms in self.cached_map(_source_task,tasks()):
        if tuple(L(*v) for v in rc)!=expected:raise ValueError('worker boundary differs')
        for state,co in terms:
            key=tuple(L(*v) for v in state);out[key]=out.get(key,F(0))+decode_fraction(co)
    out={s:c for s,c in out.items() if c}
    self.events.append({'input_states':len(values),'output_states':len(out),'total_seconds':time.perf_counter()-start,'parallel':True,'partition':'source'})
    return expected,out
