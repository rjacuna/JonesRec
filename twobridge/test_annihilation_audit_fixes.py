"""Audit regressions: exact witnesses, exceptional primes, provenance and replay."""
import copy
import json
import sqlite3
import tempfile
from pathlib import Path
from sage.all import QQ,GF,PolynomialRing,vector
from annihilation_trace import ForwardTrace,ore_product
from annihilation_checks import orbit_rows,upper_endpoint_certificate,milestone,implementation_manifest
from annihilation_division_crt import compatible_cohorts,reconstruct_division,exact_product_with_remainder
from ore_crt_division import encode,product
from annihilation_inputs import load,stored_operator
from skein_store import Store,digest


def reject(f,label):
    try:f()
    except (ValueError,ZeroDivisionError):return
    raise AssertionError('accepted '+label)


def check():
    S=ForwardTrace([['z']],['1'])
    H=[S.K(1)];target=S.observe(H)
    # Companion row e0,Ee0,... has an exact dependence in dimension two.
    R=[-S.T[1,0],-S.T[1,1],S.K(1)]
    saved=orbit_rows(S,H,R)
    assert orbit_rows(S,H,R,saved=saved)==saved
    bad=copy.deepcopy(saved);bad[0]['row'][0]='2'
    reject(lambda:orbit_rows(S,H,R,saved=bad),'wrong orbit initial binding')
    bad=copy.deepcopy(saved);bad[1]['row'][0]='1'
    reject(lambda:orbit_rows(S,H,R,saved=bad),'wrong semilinear orbit link')
    reject(lambda:orbit_rows(S,H,[R[0]+1]+R[1:],saved=saved),'wrong polynomial dependence')
    assert S.observe([S.K(1)])==target
    original=S.shift;S.shift=lambda *args:(_ for _ in ()).throw(AssertionError('unused terminal shift'))
    assert S.observe([S.K(1),S.K(0)])==target
    S.shift=original
    for d in range(5):
        for m in range(4):assert upper_endpoint_certificate(d,m,d+m,d)['checked_integer_inequalities']
    reject(lambda:upper_endpoint_certificate(2,3,4,2),'incorrect endpoint bound')
    reject(lambda:load('5_2',presentation=[27,8]),'conflicting built-in presentation')
    reject(lambda:load('3_1',braid=[-1,-1,-1]),'conflicting built-in braid')
    # First modular prime loses the q leading term; later normal images must
    # form their OWN cohort instead of repeatedly being dropped.
    images=[]
    for prime in (5,101,103):
        F=PolynomialRing(GF(prime),names=('q','x')).fraction_field();q,x=F.gens()
        images.append((prime,[encode(1/(5*q+x))]))
    cohorts=compatible_cohorts(images)
    assert [101,103] in cohorts and [5] in cohorts
    K=PolynomialRing(QQ,names=('q','x')).fraction_field();q,x=K.gens()
    A=[x/(q+1),K(1)];Q=[1/(5*q+x),(q+x)/(q*x+1)]
    P=product(Q,A);P[0]+=1/(q+x);rem=[1/(q+x)]
    assert exact_product_with_remainder(P,A,Q,rem)
    assert not exact_product_with_remainder(P,A,Q,[])
    with tempfile.TemporaryDirectory() as directory:
        store=Store(Path(directory)/'check.sqlite')
        quotient,remainder=reconstruct_division(P,A,store,'division-test')
        assert quotient==Q and remainder==rem
        assert reconstruct_division(P,A,store,'division-test')==(Q,rem)
        # Interrupt AFTER saving a division step; resume from that exact prefix.
        original_put=store.put;stopped=[]
        def interrupted_put(task,kind,slot,value):
            answer=original_put(task,kind,slot,value)
            if kind=='division_step' and not stopped:
                stopped.append(True);raise RuntimeError('simulated interruption')
            return answer
        store.put=interrupted_put
        try:reconstruct_division(P,A,store,'interrupted-division')
        except RuntimeError:pass
        else:raise AssertionError('division interruption did not execute')
        store.put=original_put
        assert reconstruct_division(P,A,store,'interrupted-division')==(Q,rem)
        # Interrupt polynomial orbit construction and forbid rewriting its saved row.
        stopped=[]
        def interrupted_orbit_put(task,kind,slot,value):
            answer=original_put(task,kind,slot,value)
            if kind=='verified_orbit_witness' and not stopped:
                stopped.append(True);raise RuntimeError('simulated orbit interruption')
            return answer
        store.put=interrupted_orbit_put
        try:orbit_rows(S,H,R,store,'interrupted-orbit')
        except RuntimeError:pass
        else:raise AssertionError('orbit interruption did not execute')
        def resumed_put(task,kind,slot,value):
            if kind=='verified_orbit_witness' and slot==0:raise AssertionError('recomputed saved orbit row')
            return original_put(task,kind,slot,value)
        store.put=resumed_put
        resumed=orbit_rows(S,H,R,store,'interrupted-orbit')
        assert orbit_rows(S,H,R,saved=resumed)==resumed
        store.put=original_put
        # All fixed parameter probes may vanish identically for every prime.
        # Symbolic pivot selection must still finish, with the u=t fallback.
        import annihilation_orbit_crt as crt
        old_db,old_export=crt.DEFAULT_DB,crt.immutable_export
        crt.DEFAULT_DB=store.path;crt.immutable_export=lambda name,data:name
        try:
            parent='all-rank-probes-singular'
            store.put(parent,'input',0,{'trace':{'initial':['1','1']},'stored_H':{'order':0}})
            factor='(t-16)*(t-3)*(t-5)'
            for i,row in enumerate(([factor,'0'],['0',factor],[factor,factor])):
                store.put(parent,'orbit',i,{'row':row,'scale':'1'})
            image=crt.worker(parent,2,536870909)
            spec=store.get(image,'input',0);prepared=store.get(spec['input_task'],'prepared',0)
            assert prepared['descent_power']==1
            assert store.get(image,'result',0)['full_symbolic_modular_identity']
            try:crt.worker(parent,0,536870909)
            except ValueError as error:assert str(error)=='modular orbit is independent'
            else:raise AssertionError('missed symbolic order-zero independence')
            second=parent+'-underestimated'
            store.put(second,'input',0,{'trace':{'initial':['1','1']},'stored_H':{'order':0}})
            store.put(second,'orbit',0,{'row':['1','0'],'scale':'1'})
            store.put(second,'orbit',1,{'row':['0',factor],'scale':'1'})
            try:crt.worker(second,1,536870909)
            except ValueError as error:assert str(error)=='modular orbit is independent'
            else:raise AssertionError('missed independence beyond sampled rank')
        finally:crt.DEFAULT_DB,crt.immutable_export=old_db,old_export
        counter=[]
        assert milestone(store,'test','stage',{'a':1},lambda:counter.append(1) or {'ok':1})=={'ok':1}
        assert milestone(store,'test','stage',{'a':1},lambda:(_ for _ in ()).throw(AssertionError()))=={'ok':1}
        milestone(store,'test','stage',{'a':2},lambda:counter.append(2) or {})
        assert counter==[1,2]
        ops=Path(directory)/'ops.sqlite'
        with sqlite3.connect(ops) as db:
            db.execute('CREATE TABLE ops(id INTEGER,knot TEXT,kind TEXT,ord INTEGER,coeffs TEXT,valid INTEGER,terms INTEGER)')
            db.execute('INSERT INTO ops VALUES(1,?,?,?,?,?,?)',('toy','C',1,'[[0,0,0,1]]',1,1))
            db.execute('INSERT INTO ops VALUES(2,?,?,?,?,?,?)',('toy','C',1,'[[0,0,0,2]]',1,1))
        assert stored_operator('toy','C',ops)['revision']==2
        assert stored_operator('toy','C',ops,revision=1)['coefficients']==[[0,0,0,1]]
        reject(lambda:stored_operator('toy','C',ops,revision=3),'missing pinned revision')
    manifest=implementation_manifest()
    assert 'twobridge/quantum_longitude.py' in manifest['files']
    assert 'skein/recoupling.py' in manifest['files'] and 'sage' in manifest['backend']
    print('PASS orbit initial/link/dependence corruption, unused shift, endpoint inequalities, overrides, exceptional-first-prime cohorts, CRT quotient/remainder, checkpoints, historical revisions and dependency binding',flush=True)


if __name__=='__main__':check()
