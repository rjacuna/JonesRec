"""Sage object transfer over private worker pipes, never persistent checkpoints.

ProcessPool already uses pickle for trusted local callables/arguments. Keeping
Sage polynomials in their native representation avoids walking every term in
Python twice per event. Disk artifacts always use the checked structural codec.
"""
from concurrent.futures import ProcessPoolExecutor
import multiprocessing,time,os
import generic as G
from generic import F,L
import checkpoints as CP
from resources import memory_snapshot
from kernels import transitions,next_colors

def sum_terms(terms):
    result=None
    for value,co in terms:
        term=value*co
        result=term if result is None else result+term
    return F(0) if result is None else result

def destination_task(rows):
    out=[]
    for target,terms in rows:
        if CP.STOP:raise SystemExit(75)
        result=sum_terms(terms)
        if result:out.append((target,result))
    return out

def source_task(payload):
    import psutil,ctypes
    # A warm worker must not retain a frontier-sized algebra cache forever.
    if psutil.Process().memory_info().rss>int(os.environ.get('FUSION_WORKER_CACHE_BYTES',str(1024**3))):
        G.clear_caches()
        if os.name=='posix':
            try:ctypes.CDLL(None).malloc_trim(0)
            except AttributeError:pass
    colors,rows,event,reverse=payload
    colors=tuple(L(*c) for c in colors);values={tuple(L(*v) for v in s):c for s,c in rows}
    rc,result=G.serial_step(colors,values,event,reverse)
    return [tuple(c) for c in rc],[(tuple(tuple(v) for v in s),c) for s,c in result.items()]

def ensure(pool):
    if pool.pool is None:pool.pool=ProcessPoolExecutor(pool.workers,mp_context=multiprocessing.get_context('spawn'))

def evaluate(pool,fn,jobs):
    ensure(pool)
    # At most twice the global worker budget is in flight; results are merged
    # in deterministic submission order, with stop forwarding and grace timeout.
    from collections import deque
    queue=deque();jobs=iter(jobs);done=False
    while queue or not done:
        if CP.STOP:raise SystemExit(75)
        while not done and len(queue)<max(1,min(pool.workers,(memory_snapshot()['available_bytes']-pool.reserve)//(256*2**20))):
            try:queue.append(pool.pool.submit(fn,next(jobs)))
            except StopIteration:done=True
        if queue:yield pool.wait_future(queue.popleft())

def step(pool,colors,values,event,reverse):
    start=time.monotonic();out={}
    if memory_snapshot()['available_bytes']<pool.reserve:
        CP.STOP=True;CP.REQUEST=True;raise SystemExit(75)
    if pool.partition=='source':
        input_rows=list(values.items());chunk=max(1,min(int(os.environ.get('FUSION_SOURCE_BATCH_ROWS','32')),(len(input_rows)+pool.workers-1)//pool.workers))
        jobs=(([tuple(c) for c in colors],[(tuple(tuple(v) for v in s),c) for s,c in input_rows[i:i+chunk]],event,reverse) for i in range(0,len(input_rows),chunk))
        expected=next_colors(colors,event,reverse)
        for rc,rows in evaluate(pool,source_task,jobs):
            if tuple(L(*c) for c in rc)!=expected:raise ValueError('source boundary mismatch')
            for target,value in rows:
                key=tuple(L(*v) for v in target);previous=out.get(key);out[key]=value if previous is None else previous+value
    else:
        groups={}
        for state,value in values.items():
            for target,co in transitions(colors,state,event,reverse):
                if co:groups.setdefault(tuple(tuple(v) for v in target),[]).append((value,co))
        bins=[[] for _ in range(min(len(groups),2*pool.workers))];sizes=[0]*len(bins)
        for target,terms in sorted(groups.items(),key=lambda row:-len(row[1])):
            slot=min(range(len(bins)),key=sizes.__getitem__);bins[slot].append((target,terms));sizes[slot]+=len(terms)
        for rows in evaluate(pool,destination_task,bins):
            for target,value in rows:
                key=tuple(L(*v) for v in target)
                if key in out:raise ValueError('overlapping destination tasks')
                out[key]=value
        expected=next_colors(colors,event,reverse)
    out={s:c for s,c in out.items() if c}
    pool.events.append({'transport':'native-private-pipe','partition':pool.partition,'input_states':len(values),'output_states':len(out),'total_seconds':time.monotonic()-start,'parallel':True})
    return expected,out

def recouple_task(payload):
    index,prefix,suffix,rows,colors,p,n=payload
    prefix=tuple(L(*v) for v in prefix);suffix=tuple(L(*v) for v in suffix);colors=tuple(L(*v) for v in colors)
    group={tuple(L(*v) for v in s):c for s,c in rows};u=prefix[-1] if prefix else colors[0];total=suffix[0];block=colors[p:p+n];peak=len(group)
    for stage in range(n-1):
        if CP.STOP:raise SystemExit(75)
        new={}
        for local,value in group.items():
            prev=block[0] if stage==0 else local[stage-1];following=block[stage+1];terminal=total if stage==n-2 else local[stage+1]
            for e in G.intersect(prev,following,u,terminal):
                co=G.recouple(u,prev,local[stage],following,terminal,e)
                if co:
                    target=local[:stage]+(e,)+local[stage+1:];term=value*co;old=new.get(target);new[target]=term if old is None else old+term
        group={s:c for s,c in new.items() if c};peak=max(peak,len(group))
    return index,[(tuple(tuple(v) for v in prefix+s+suffix),c) for s,c in group.items()],peak

def adaptive_groups(pool,jobs):
    """One in-flight group per admitted slot; retain deterministic result order."""
    from collections import deque
    from fusion_admission import FusionAdmission
    import json
    policy=FusionAdmission(pool.workers,pool.reserve)
    pending=deque();jobs=iter(jobs);done=False;reported=None
    while pending or not done:
        available=memory_snapshot()['available_bytes']
        if available<pool.reserve:
            CP.STOP=True;CP.REQUEST=True
            raise SystemExit(75)
        limit=policy.update(available)
        if limit!=reported:
            print(json.dumps({'phase':'fusion_admission','active_limit':limit,'maximum':pool.workers,'available_bytes':available,'reserve_bytes':pool.reserve,'worker_estimate_bytes':policy.per_worker}),flush=True)
            reported=limit
        while not done and len(pending)<limit:
            if CP.STOP:raise SystemExit(75)
            try:job=next(jobs)
            except StopIteration:done=True;break
            if limit==1 and not pending:
                # Local work uses the existing process and its warm algebra caches.
                yield recouple_task(job)
                break
            ensure(pool);pending.append(pool.pool.submit(recouple_task,job))
        if pending:yield pool.wait_future(pending.popleft())


def fuse_groups(pool,colors,entries,p,n,start=0):
    jobs=((i,[tuple(v) for v in prefix],[tuple(v) for v in suffix],[(tuple(tuple(v) for v in s),c) for s,c in group.items()],[tuple(v) for v in colors],p,n) for i,((prefix,suffix),group) in enumerate(entries) if i>=start)
    for i,rows,peak in adaptive_groups(pool,jobs):yield i,{tuple(L(*v) for v in s):c for s,c in rows},peak
