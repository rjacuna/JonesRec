"""Durable attempt progress, separate from immutable mathematical results.

python3 twobridge/certification_progress.py --db out/skein_longitude.sqlite --run RUN_ID
"""
import argparse
import hashlib
from contextlib import contextmanager, closing
from contextvars import ContextVar
import json
import os
import sqlite3
import time
import uuid

_active = ContextVar('certification_progress', default=None)


def report(event, **details):
    active = _active.get()
    if active is None:
        return
    store, run_id, verbose, started = active
    if 'task' in details:
        details['work_task'] = details.pop('task')
    data = dict(details, event=event, run_id=run_id, pid=os.getpid(),
                elapsed_seconds=round(time.monotonic()-started, 3))
    store.event(run_id, 'certification_progress', **data)
    if verbose:
        print('PROGRESS '+json.dumps(data, sort_keys=True), flush=True)


@contextmanager
def attempt(store, verbose=False, **details):
    if _active.get() is not None:
        yield _active.get()[1]
        return
    run_id = 'certification-run-'+uuid.uuid4().hex
    token = _active.set((store, run_id, verbose, time.monotonic()))
    print('PROGRESS RUN', run_id, 'DB', store.path, flush=True)
    try:
        report('run_started', **details)
        yield run_id
    except BaseException as error:
        report('run_failed', error_type=type(error).__name__, error=str(error))
        raise
    else:
        report('run_completed')
    finally:
        _active.reset(token)


@contextmanager
def stage(name, **details):
    stage_id = uuid.uuid4().hex
    report('stage_started', stage=name, stage_id=stage_id, **details)
    try:
        yield
    except BaseException as error:
        report('stage_failed', stage=name, stage_id=stage_id,
               error_type=type(error).__name__, error=str(error), **details)
        raise
    else:
        report('stage_completed', stage=name, stage_id=stage_id, **details)


def status(path, run_id=None):
    # Read-only: checking progress must not create a DB or alter computation.
    from pathlib import Path
    uri = Path(path).resolve().as_uri()+'?mode=ro'
    records = {}
    def read(candidate):
        origin = str(candidate.resolve())
        try:
            with closing(sqlite3.connect(candidate.resolve().as_uri()+'?mode=ro',uri=True,timeout=10)) as db:
                rows=db.execute("SELECT id,task,payload,created FROM skein_events WHERE kind='certification_progress'"+
                                (" AND task=?" if run_id else ''), (run_id,) if run_id else ()).fetchall()
                for ident,task,payload,created in rows:
                    records[origin,ident]=dict(json.loads(payload),recorded_at=created,origin_store=origin,origin_sequence=ident)
                imported=db.execute("SELECT o.payload FROM skein_bindings b JOIN skein_objects o ON b.object_hash=o.hash "
                                    "WHERE b.task='imported-events' AND b.kind='event'").fetchall()
                for (text,) in imported:
                    event=json.loads(text)
                    if event['kind']=='certification_progress' and (run_id is None or event['task']==run_id):
                        records[event['origin_store'],event['origin_id']]=dict(event['payload'],origin_store=event['origin_store'],
                            origin_sequence=event['origin_id'])
        except sqlite3.OperationalError as error:
            if 'no such table' not in str(error): raise
    root=Path(path).resolve();read(root)
    # Shards expose progress during computation, before their atomic import.
    shard_name=hashlib.sha256(str(root).encode()).hexdigest()[:24]+'.sqlite'
    for shard in sorted((root.parent/'parallel-shards').glob('*/'+shard_name)): read(shard)
    values=sorted(records.values(),key=lambda v:(v.get('elapsed_seconds',0),v['origin_store'],v['origin_sequence']))
    return values if run_id else values[-20:]



if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--db', required=True); ap.add_argument('--run')
    args = ap.parse_args()
    print(json.dumps(status(args.db, args.run), indent=2))
