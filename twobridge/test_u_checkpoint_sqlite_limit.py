"""Actual Laurent guard/resume under a deliberately tiny SQLite row limit."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
from test_skein_checkpoints import LimitedStore
from skein_checkpoints import save_frontier,load_frontier
from skein_store import Store
from le_geometry import peripheral,as_curve
from u_laurent_engine import compile_diagram,evaluate

spec,_=compile_diagram([as_curve(peripheral(5,1,0)[0])],r3=200,beam=50)
expected,stats=evaluate(spec)
with TemporaryDirectory() as directory:
    store=LimitedStore(Path(directory)/'small.sqlite')
    def bounded(store,task,layer,peak,states):
        return save_frontier(store,task,layer,peak,states,max_chunk_bytes=2048,terms_per_fragment=100)
    with patch('u_laurent_engine.save_frontier',bounded):
        try:evaluate(spec,store,'run',max_states=0)
        except RuntimeError:pass
        else:raise AssertionError('guard did not fire')
        slots=store.slots('run','laurent_frontier');assert slots
        first=store.get('run','laurent_frontier',slots[0]);assert first['schema']=='laurent-frontier-chunks-v1'
        # Snapshot the early frontier before latest-only retention retires it.
        legacy={'layer':first['layer'],'peak':first['peak'],
                'states':[[k,[[*m,c] for m,c in p.items()]] for k,p in load_frontier(store,'run',first).items()]}
        actual,stats=evaluate(spec,store,'run',max_states=100000)
        assert actual==expected
        assert evaluate(spec,store,'run')[0]==expected
        # The historical monolithic format at an intermediate layer resumes too.
        store.put('legacy','laurent_frontier',legacy['layer'],legacy)
        assert evaluate(spec,store,'legacy')[0]==expected
    with store.connect() as db:
        assert db.execute('SELECT max(length(CAST(payload AS BLOB))) FROM skein_objects').fetchone()[0]<=8192
print('PASS actual 5_1 Laurent checkpoint/resume, SQLite 8KiB row limit, exact equality and old checkpoint compatibility')
