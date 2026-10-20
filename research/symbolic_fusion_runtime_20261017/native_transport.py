"""Sage object transfer over private worker pipes, never persistent checkpoints.

ProcessPool already uses pickle for trusted local callables/arguments. Keeping
Sage polynomials in their native representation avoids walking every term in
Python twice per event. Disk artifacts always use the checked structural codec.
"""
from concurrent.futures import ProcessPoolExecutor
import multiprocessing,time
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
        while not done and len(queue)<2*pool.workers:
            try:queue.append(pool.pool.submit(fn,next(jobs)))
            except StopIteration:done=True
        if queue:yield pool.wait_future(queue.popleft())

def step(pool,colors,values,event,reverse):
    start=time.monotonic();out={}
    if pool.partition=='source':
        rows=list(values.items());chunk=max(1,(len(rows)+2*pool.workers-1)//(2*pool.workers))
        jobs=(([tuple(c) for c in colors],[(tuple(tuple(v) for v in s),c) for s,c in rows[i:i+chunk]],event,reverse) for i in range(0,len(rows),chunk))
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

def fuse_groups(pool,colors,entries,p,n,start=0):
    jobs=((i,[tuple(v) for v in prefix],[tuple(v) for v in suffix],[(tuple(tuple(v) for v in s),c) for s,c in group.items()],[tuple(v) for v in colors],p,n) for i,((prefix,suffix),group) in enumerate(entries) if i>=start)
    # Honor the same admission reserve as structural transport. The parent
    # also monitors current headroom while waiting for any admitted worker.
    parallel=pool.workers>1 and memory_snapshot()['available_bytes']>2*pool.reserve
    answers=evaluate(pool,recouple_task,jobs) if parallel else map(recouple_task,jobs)
    for i,rows,peak in answers:yield i,{tuple(L(*v) for v in s):c for s,c in rows},peak
