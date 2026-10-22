"""Bounded exact channel partials; the coordinator owns the resumable prefix.

Only matching coefficients from one small candidate range cross a private pipe.
No worker receives either complete frontier. Partial sums are merged in candidate
order, and the committed cursor advances only after the whole batch is merged.
"""
from collections import deque
import pickle,time,json
import checkpoints as CP
from generic import F,L
from resources import memory_snapshot
from fusion_admission import FusionAdmission,GIB
from native_transport import ensure

MAX_ROWS=32
MAX_PAYLOAD=4*1024**2

def task(payload):
    colors,p,n,rows=payload
    colors=tuple(L(*c) for c in colors)
    from run import fused_norm,block_channel
    weights={}
    for state,left,right in rows:
        state=tuple(L(*v) for v in state)
        if CP.STOP:raise SystemExit(75)
        channel=block_channel(colors,state,p,n)
        weights[channel]=weights.get(channel,F(0))+left*right*fused_norm(colors,state,p,n)
    return {tuple(k):v for k,v in weights.items()}

def payloads(items,right,colors,p,n,start):
    cursor=start
    while cursor<len(items):
        end=min(cursor+MAX_ROWS,len(items))
        while True:
            rows=[(tuple(tuple(label) for label in s),v,right[s]) for s,v in items[cursor:end] if s in right]
            payload=(tuple(tuple(c) for c in colors),p,n,rows)
            size=len(pickle.dumps(payload,protocol=5))
            if size<=MAX_PAYLOAD or end==cursor+1:break
            end=cursor+max(1,(end-cursor)//2)
        yield cursor,end,payload,size
        cursor=end

def accumulate(pool,items,right,colors,p,n,start,weights,checkpoint,emit):
    # Larger than fusion's estimate: rational partials may grow during summation.
    policy=FusionAdmission(min(2,pool.workers),max(pool.reserve,4*GIB),per_worker=2*GIB)
    pending=deque();jobs=iter(payloads(items,right,colors,p,n,start));done=False
    cursor=start;reported=None
    def merge(end,partial):
        nonlocal cursor
        for channel,value in partial.items():
            channel=L(*channel);weights[channel]=weights.get(channel,F(0))+value
        cursor=end
        checkpoint(cursor,weights)
    try:
        while pending or not done:
            if CP.STOP:raise SystemExit(75)
            available=memory_snapshot()['available_bytes']
            limit=policy.update(available)
            if available<pool.reserve:CP.STOP=True;raise SystemExit(75)
            if limit!=reported:
                emit(phase='weight_admission',active_limit=limit,maximum=min(2,pool.workers),
                     available_bytes=available,reserve_bytes=policy.reserve,
                     worker_estimate_bytes=policy.per_worker,max_batch_rows=MAX_ROWS,max_payload_bytes=MAX_PAYLOAD)
                reported=limit
            # Drain submitted work before switching to local serial execution.
            while not done and len(pending)<limit:
                if limit==1 and pending:break
                try:begin,end,payload,size=next(jobs)
                except StopIteration:done=True;break
                if limit==1 or size>MAX_PAYLOAD:
                    # Preserve prefix order even for one unusually large record.
                    while pending:
                        lo,hi,future=pending.popleft()
                        if lo!=cursor:raise ValueError('noncontiguous weight batch')
                        merge(hi,pool.wait_future(future))
                    if begin!=cursor:raise ValueError('noncontiguous serial weight batch')
                    merge(end,task(payload));break
                ensure(pool);pending.append((begin,end,pool.pool.submit(task,payload)))
            if pending:
                begin,end,future=pending.popleft()
                if begin!=cursor:raise ValueError('noncontiguous parallel weight batch')
                merge(end,pool.wait_future(future))
    except BaseException:
        # In-flight partials are deliberately uncommitted; replay cannot double count.
        checkpoint(cursor,weights,force=True)
        raise
    return weights
