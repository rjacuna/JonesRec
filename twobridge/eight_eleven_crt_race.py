"""Finish the symbolic-q CRT race without waiting for generic Ore division.

Poll only immutable task milestones. Reconstruct each new complete prefix;
add a prime if reconstruction or its final exact product check fails. The
generic calculation is never stopped. This is a foreground CLI suitable for
launching as a persistent local computation, not a scheduler automation.
"""
import argparse,time,hashlib
from pathlib import Path
from sage.all import previous_prime,GF,PolynomialRing
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB
from eight_eleven_symbolic_crt import worker,reconstruct,PARENT
from ore_crt_division import unpack,pack,encode,decode,shift,parse_integer_fraction


class StreamingQuotients:
    """Publish final quotient coefficients from completed descending D steps.

    R_j=(sigma(R0_(j-1))-h*R0_j)/sigma(D_40) for j>0.
    Only R_0 requires the final inhomogeneous remainder. No result certificate
    is published until the source worker has checked the complete identity.
    """
    def __init__(self,store):self.store=store;self.cache={}

    def refresh(self,worker_task):
        store=self.store;design=store.get(worker_task,'input',0)
        if design.get('strategy')!='inhomogeneous-first':return worker_task
        source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
        task=digest({'schema':'streaming-eight-eleven-quotient-v1','worker':worker_task,'source':source})
        streamed=dict(design,streamed_from_worker=worker_task,stream_source_sha256=source)
        store.put(task,'input',0,streamed)
        done=store.get(worker_task,'result',0)
        if done is not None:
            for i in range(29):store.put(task,'quotient',i,store.get(worker_task,'quotient',i))
            store.put(task,'result',0,dict(done,task=task,design=streamed,source_worker=worker_task))
            return task
        slots=store.slots(worker_task,'inhomogeneous_division')
        if not slots:return task
        # With monic A, the leading remainder already gives the NEXT R0
        # coefficient before the next layer's fourteen subtractions finish.
        last=min(map(int,slots));missing=[j for j in range(max(1,last),29)
                                        if store.get(task,'quotient',j) is None]
        if not missing:return task
        if worker_task not in self.cache:
            field=PolynomialRing(GF(design['prime']),names=('q','x')).fraction_field()
            f=shift(parse_integer_fraction(store.get(PARENT,'forcing',0),field),16)
            h=shift(f,1)/f
            leading=shift(parse_integer_fraction(store.get(PARENT,'coefficient',24),field),17)
            self.cache[worker_task]=(field,h,leading)
        field,h,leading=self.cache[worker_task]
        state=unpack(store.get(worker_task,'inhomogeneous_division',last))
        for j in missing:
            previous=decode(state['remainder'][-1] if j==last else state['quotient'][j-1],field)
            current=decode(state['quotient'][j],field) if j<28 else field(0)
            value=(shift(previous,1)-h*current)/leading
            store.put(task,'quotient',j,pack(encode(value)))
            print('STREAM quotient',j,'prime',design['prime'],flush=True)
        return task


def run(tasks,poll=30):
    store=Store(DEFAULT_DB);started=time.time();seen=None;all_tasks=list(tasks)
    streaming=StreamingQuotients(store)
    while True:
        # Two strategies may race at the same prime. Prefer a completed
        # one, then the one with more final quotient coefficients saved.
        by_prime={}
        for original_task in all_tasks:
            task=streaming.refresh(original_task)
            spec=store.get(task,'input',0)
            if spec is None:raise ValueError('task has not initialized: '+task)
            score=(store.get(task,'result',0) is not None,len(store.slots(task,'quotient')))
            p=spec['prime']
            if p not in by_prime or score>by_prime[p][0]:by_prime[p]=(score,task)
        selected=[by_prime[p][1] for p in sorted(by_prime)]
        signature=tuple((t,tuple(store.slots(t,'quotient')),store.get(t,'result',0) is not None)
                        for t in selected)
        if signature!=seen:
            print('milestones',[(t[:12],len(slots),done) for t,slots,done in signature],
                  'seconds',round(time.time()-started,2),flush=True)
            crt=reconstruct(selected)
            seen=signature
            if all(done for t,slots,done in signature):
                ready=len(store.slots(crt,'candidate'))==29
                if ready:
                    try:
                        reconstruct(selected,verify=True)
                        print('WINNER CRT exact generic product; seconds',round(time.time()-started,2),flush=True)
                        return crt
                    except ValueError as error:
                        print('candidate rejected by exact check',str(error),flush=True)
                prime=int(previous_prime(min(by_prime)))
                print('adding prime',prime,flush=True)
                all_tasks.append(worker(prime,inhomogeneous_first=True))
                seen=None
                continue
        time.sleep(poll)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tasks',nargs='+',required=True)
    args=parser.parse_args();run(args.tasks)
