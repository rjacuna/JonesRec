"""CRT orbit reconstruction, projective normalization and corruption rejection."""
import json
import tempfile
from pathlib import Path
from sage.all import GF,PolynomialRing
import annihilation_orbit_crt as crt
from annihilation_trace import ForwardTrace,ore_product
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB


def check():
    from certify_stored_annihilation import source_hashes
    records=[json.loads(p.read_text()) for p in (ROOT/'aj/data').glob('stored_A_3_1_geometric_*.json')]
    original=next(d for d in records if d['design']['stored_H']['revision']==332)
    parent=original['task']
    with tempfile.TemporaryDirectory() as directory:
        path=Path(directory)/'crt.sqlite';store=Store(path)
        store.put(parent,'input',0,original['design'])
        archived=original['H_certificate']['orbit_witness']
        if len(archived)!=8:raise ValueError('archived trefoil orbit has wrong order')
        for j,row in enumerate(archived):store.put(parent,'orbit',j,row)
        old_db,old_export=crt.DEFAULT_DB,crt.immutable_export
        crt.DEFAULT_DB=path;crt.immutable_export=lambda name,data:name+'_'+digest(data)[:16]
        try:
            primes=[536870909,536870879]
            tasks=[crt.worker(parent,7,p) for p in primes]
            result=crt.reconstruct(tasks)
            if result is None:raise AssertionError('two primes insufficient for regression fixture')
            trace=original['design']['trace'];S=ForwardTrace(trace['U_polynomial_in_z'],trace['initial'])
            stored=original['design']['stored_H']
            H=[sum(S.K(c)*S.q**e*S.s**j for b,j,e,c in stored['coefficients'] if b==i)
               for i in range(stored['order']+1)]
            R=list(map(S.K,result['left_multiplier']))
            assert S.observe(ore_product(R,H,S.shift,S.K(0)))==0
            # Resumption is idempotent and performs no new kernel solves.
            assert [crt.worker(parent,7,p) for p in primes]==tasks
            assert crt.reconstruct(tasks)==result
            bad=[]
            for task,p in zip(tasks,primes):
                spec=dict(store.get(task,'input',0),method='deliberately-corrupted-test-image')
                fake=digest(spec);store.put(fake,'input',0,spec)
                K=PolynomialRing(GF(p),names=('u','s')).fraction_field()
                for j in range(8):
                    image=store.get(task,'coefficient',j)
                    if j==0:
                        value=crt.decode(crt.unpack(image),K)+1
                        image=crt.pack(crt.encode(value))
                    store.put(fake,'coefficient',j,image)
                store.put(fake,'result',0,{'deliberate_corruption':True});bad.append(fake)
            assert crt.reconstruct(bad) is None
            try:crt.reconstruct([tasks[0],tasks[0]])
            except ValueError:pass
            else:raise AssertionError('duplicate prime accepted')
        finally:crt.DEFAULT_DB,crt.immutable_export=old_db,old_export
    print('PASS symbolic CRT/Wang orbit witness, exact original identity, immutable resumption, false candidate rejection and duplicate-prime rejection',flush=True)


if __name__=='__main__':check()
