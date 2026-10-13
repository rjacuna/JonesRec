"""Integration: an exceptional first image cannot anchor automatic CRT.

Inject an incompatible first normalization profile; the driver must retain
it, select a subsequent ordinary cohort, and pass the exact orbit check.
"""
import json
import tempfile
from pathlib import Path
from sage.all import GF,PolynomialRing
import automate_stored_annihilation as auto
import annihilation_orbit_crt as crt
from annihilation_trace import ForwardTrace
from annihilation_checks import orbit_rows
from skein_store import Store,digest
from trefoil_pipeline import ROOT


def check():
    fixture=json.loads(next((ROOT/'aj/data').glob('stored_A_3_1_geometric_*.json')).read_text())
    trace=fixture['design']['trace'];H=fixture['design']['stored_H'];A=fixture['design']['stored_A']
    patches=[]
    def patch(module,name,value):patches.append((module,name,getattr(module,name)));setattr(module,name,value)
    with tempfile.TemporaryDirectory() as directory:
        path=Path(directory)/'cohorts.sqlite';store=Store(path);calls=[];undefined=[]
        def export(name,data):
            p=Path(directory)/(name+'_'+digest(data)+'.json');p.write_text(json.dumps(data));return str(p)
        real=auto.worker
        for module in (auto,crt):patch(module,'DEFAULT_DB',path);patch(module,'immutable_export',export)
        patch(auto,'load',lambda *args:trace)
        patch(auto,'stored_operator',lambda knot,kind:H if kind=='C' else A)
        def worker(parent,order,prime,store=None):
            if not undefined:
                undefined.append(prime);raise ZeroDivisionError('injected undefined modular coefficient')
            task=real(parent,order,prime,store=store);calls.append(task)
            if len(calls)!=1:return task
            design=dict(store.get(task,'input',0),method='injected-exceptional-profile')
            fake=digest(design);store.put(fake,'input',0,design)
            F=PolynomialRing(GF(prime),names=('u','s')).fraction_field();u,s=F.gens();changed=False
            for i in range(order+1):
                image=store.get(task,'coefficient',i);value=crt.decode(crt.unpack(image),F)
                if value and i<order and not changed:
                    image=crt.pack(crt.encode(value/(u**100+s+1)));changed=True
                store.put(fake,'coefficient',i,image)
            assert changed
            store.put(fake,'result',0,{'synthetic_profile_injection':True})
            return fake
        patch(auto,'worker',worker)
        def certify(*args, **kwargs):
            assert kwargs == {'H_revision':H['revision'],'A_revision':A['revision']}
            witness=json.loads(Path(args[4]).read_text());S=ForwardTrace(trace['U_polynomial_in_z'],trace['initial'])
            operator=[sum(S.K(c)*S.q**e*S.s**j for b,j,e,c in H['coefficients'] if b==i) for i in range(H['order']+1)]
            orbit_rows(S,operator,list(map(S.K,witness['left_multiplier'])),saved=witness['orbit_witness'])
            assert undefined and len(calls)>1 and witness['modular_tasks'] and calls[0] not in witness['modular_tasks']
            return witness
        patch(auto,'certify',certify)
        try:
            result=auto.run('3_1');assert auto.run('3_1')==result
        finally:
            for module,name,value in reversed(patches):setattr(module,name,value)
    print('PASS automatic driver escapes an injected exceptional first profile and verifies a later ordinary cohort',flush=True)


if __name__=='__main__':check()
