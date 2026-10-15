"""Real small-knot regression: interrupted V must leave published U intact."""
import json,runpy,tempfile
from pathlib import Path
from sage.all import matrix
from trefoil_pipeline import ROOT
from skein_store import Store,digest
from annihilation_checks import implementation_manifest
from quantum_longitude import K
engine=runpy.run_path(str(ROOT/'twobridge/certify_knot.sage'))
globals_=engine['build'].__globals__;original=globals_['report'];calls=[]
class VInterrupted(RuntimeError):pass
with tempfile.TemporaryDirectory() as folder:
    store=Store(Path(folder)/'test.sqlite');geo=engine['geometry']('3_1');manifest=implementation_manifest()
    def report(event,**data):
        if event=='longitude_column_started':
            calls.append(data['slope'])
            if data['slope']=='V':
                with store.connect() as db:
                    saved=db.execute("SELECT o.payload FROM skein_bindings b JOIN skein_objects o ON o.hash=b.object_hash WHERE b.kind='U_publication'").fetchall()
                assert len(saved)==1
                publication=json.loads(saved[0][0]);assert Path(publication['path']).exists()
                raise VInterrupted()
        return original(event,**data)
    globals_['report']=report
    try:engine['build'](geo,store,manifest)
    except VInterrupted:pass
    else:raise AssertionError('expected interrupted V')
    assert calls[0]=='U' and calls[-1]=='V'
    globals_['report']=original
    result=engine['build'](geo,store,manifest)
    assert digest(engine['build'](geo,store,manifest))==digest(result)
    reference=json.loads((ROOT/'aj/data/trefoil_quantum_longitude_4d9d84c224bd3b6e.json').read_text())
    for name in ('U','V'):assert matrix(K,result[name])==matrix(K,reference[name])
    assert not store.slots(result['design_sha256'],'H_certificate')
print('PASS real U-first publication, interrupted V recovery, unchanged U/V matrices, no Hhat')
with tempfile.TemporaryDirectory() as folder:
    store=Store(Path(folder)/'cached.sqlite')
    result=engine['longitude']('3_1',store)
    with store.connect() as db:
        publications=db.execute("SELECT count(*) FROM skein_bindings WHERE kind='U_publication'").fetchone()[0]
        hproofs=db.execute("SELECT count(*) FROM skein_bindings WHERE kind='H_certificate'").fetchone()[0]
    assert publications==1 and hproofs==0 and result['stored_A_in_Ann_J']
print('PASS default cached-matrix route also publishes U and certifies A without Hhat')
