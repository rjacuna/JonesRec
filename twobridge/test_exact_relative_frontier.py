"""Independent exact reference, R3 preservation, and interrupted replay."""
import base64
import json
import zlib
from unittest.mock import patch
from pathlib import Path
from tempfile import TemporaryDirectory
from le_geometry import peripheral,as_curve
from k811_longitude_first_jet import basis
from exact_relative_frontier import compile_exact,contract_exact
from skein_store import Store,digest
from graph_bracket import bracket
from sage.all import ZZ


def check():
    with TemporaryDirectory() as directory:
        store=Store(Path(directory)/'test.sqlite')
        for p,m in [(3,1),(5,3)]:
            for j in (0,1):
                curves=[as_curve(peripheral(p,m,0)[0])]+basis(j)
                spec=compile_exact(curves,store,r3_iterations=200)
                try:contract_exact(spec,store,max_terms=0)
                except InterruptedError:pass
                else:raise AssertionError('expected durable interruption')
                original_get=store.get
                def corrupted(task,kind,slot):
                    record=original_get(task,kind,slot)
                    if kind=='exact_frontier_chunk':
                        return dict(record,uncompressed_sha256='0'*64)
                    return record
                with patch.object(store,'get',corrupted):
                    try:contract_exact(spec,store)
                    except AssertionError:pass
                    else:raise AssertionError('corrupt checkpoint was accepted')
                raw,task,reused=contract_exact(spec,store)
                expected={}
                for (a,b,c,d),coefficient in bracket(curves).d.items():
                    expected[a,b+c,d]=expected.get((a,b+c,d),0)+coefficient
                assert raw==[[*key,value] for key,value in sorted(expected.items()) if value]
                assert contract_exact(spec,store)==(raw,task,True)
                integer_store=Store(Path(directory)/f'integer-{p}-{j}.sqlite')
                assert contract_exact(spec,integer_store,coefficient_ring=ZZ)[0]==raw
                if (p,j)==(3,0):
                    manifest=store.get(task,'exact_frontier_sharded',1)
                    rows=[]
                    for ref in manifest['chunks']:
                        block=store.get(task,'exact_frontier_chunk',ref)
                        rows.extend(json.loads(zlib.decompress(base64.b64decode(block['zlib_base64']))))
                    legacy=Store(Path(directory)/'legacy.sqlite')
                    legacy.put(task,'exact_frontier',1,{'layer':1,'states':rows})
                    migrated,_,_=contract_exact(spec,legacy)
                    assert migrated==raw
                    assert legacy.get(task,'exact_frontier',1) is not None
                    assert legacy.get(task,'exact_frontier_sharded',1) is not None
                    print('PASS legacy checkpoint migration preserves original history',flush=True)
                    memory_store=Store(Path(directory)/'memory.sqlite')
                    try:contract_exact(spec,memory_store,max_memory_gib=0)
                    except InterruptedError as error:assert 'host memory budget' in str(error)
                    else:raise AssertionError('memory gate failed to checkpoint and stop')
                    assert contract_exact(spec,memory_store)[0]==raw
                    print('PASS host memory gate saves a resumable complete frontier',flush=True)
                print('PASS independent bracket, R3 moves, interrupted resume, corruption rejection, immutable replay',p,m,j,flush=True)

if __name__=='__main__':check()
