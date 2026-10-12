"""Progress is observable without modifying mathematical result bindings."""
import tempfile
from pathlib import Path
from certification_progress import attempt, stage, report, status
from skein_store import Store

with tempfile.TemporaryDirectory() as folder:
    path = Path(folder)/'progress.sqlite'; store = Store(path)
    with attempt(store, False, knot='test') as run_id:
        with stage('geometry'):
            report('kernel_checkpoint', task='kernel-task', layer=5, total_layers=10)
            assert status(path, run_id)[-1]['work_task'] == 'kernel-task'
            assert status(path, run_id)[-1]['layer'] == 5
        with attempt(store, True) as nested:
            assert nested == run_id
    rows = status(path, run_id)
    assert [r['event'] for r in rows] == ['run_started','stage_started','kernel_checkpoint','stage_completed','run_completed']
    try:
        with attempt(store, False) as failed:
            with stage('exact_check'):
                raise RuntimeError('intentional test failure')
    except RuntimeError:
        pass
    assert [r['event'] for r in status(path, failed)][-2:] == ['stage_failed','run_failed']
    with store.connect() as db:
        assert db.execute('SELECT count(*) FROM skein_bindings').fetchone()[0] == 0
    try: status(Path(folder)/'missing.sqlite')
    except Exception: pass
    else: raise AssertionError('read-only status created a database')
    assert not (Path(folder)/'missing.sqlite').exists()
print('PASS live reads, nested attempts, success/failure events, read-only status')
