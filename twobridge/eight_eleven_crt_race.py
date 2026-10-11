"""Finish the symbolic-q CRT race without waiting for generic Ore division.

Poll only immutable task milestones. Reconstruct each new complete prefix;
add a prime if reconstruction or its final exact product check fails. The
generic calculation is never stopped. This is a foreground CLI suitable for
launching as a persistent local computation, not a scheduler automation.
"""
import argparse,time
from sage.all import previous_prime
from skein_store import Store
from trefoil_pipeline import DEFAULT_DB
from eight_eleven_symbolic_crt import worker,reconstruct


def run(tasks,poll=30):
    store=Store(DEFAULT_DB);started=time.time();seen=None;all_tasks=list(tasks)
    while True:
        # Two strategies may race at the same prime. Prefer a completed
        # one, then the one with more final quotient coefficients saved.
        by_prime={}
        for task in all_tasks:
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
