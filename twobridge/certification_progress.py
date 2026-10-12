"""Durable attempt progress, separate from immutable mathematical results.

python3 twobridge/certification_progress.py --db out/skein_longitude.sqlite --run RUN_ID
"""
import argparse
from contextlib import contextmanager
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
    with sqlite3.connect(uri, uri=True, timeout=10) as db:
        if run_id is None:
            rows = db.execute("SELECT task,payload,created FROM skein_events WHERE kind='certification_progress' ORDER BY id DESC LIMIT 20").fetchall()
        else:
            rows = db.execute("SELECT task,payload,created FROM skein_events WHERE kind='certification_progress' AND task=? ORDER BY id", (run_id,)).fetchall()
    return [dict(json.loads(payload), recorded_at=created) for task, payload, created in rows]


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--db', required=True); ap.add_argument('--run')
    args = ap.parse_args()
    print(json.dumps(status(args.db, args.run), indent=2))
