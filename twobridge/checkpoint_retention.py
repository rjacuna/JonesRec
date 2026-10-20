"""Verified latest-only retention for disposable checkpoint generations.

Mathematical inputs/results remain immutable. Checkpoint writers serialize
publication and retirement, and SQLite makes retirement atomic. A failed
verification leaves the previous checkpoint intact. Set
JONESREC_CHECKPOINT_RETENTION=all to keep checkpoint history explicitly.
"""
from contextlib import contextmanager
from functools import wraps
import fcntl
import hashlib
import json
import os
from pathlib import Path
import threading

_held=threading.local()
FRONTIERS={'laurent_frontier','laurent_disk_frontier','checkpoint_commit'}


def mode():
    value=os.environ.get('JONESREC_CHECKPOINT_RETENTION','latest')
    if value not in ('latest','all'):raise ValueError('checkpoint retention must be latest or all')
    return value


@contextmanager
def checkpoint_write(store,task):
    store._ensure_route()
    path=str(Path(store.path).resolve())+'.checkpoints.lock'
    held=getattr(_held,'paths',None)
    if held is None:held=_held.paths=set()
    if path in held:
        yield;return
    with open(path,'a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX);held.add(path)
        try:yield
        finally:held.remove(path);fcntl.flock(lock,fcntl.LOCK_UN)


def checkpoint_writer(function):
    @wraps(function)
    def wrapped(store,task,*args,**kwargs):
        mode()  # Reject an invalid policy before writing any checkpoint data.
        with checkpoint_write(store,task):return function(store,task,*args,**kwargs)
    return wrapped


@checkpoint_writer
def pin_checkpoint(store,task,kind,slot,reason):
    from skein_store import digest
    value=store.get(task,kind,slot)
    if value is None:raise ValueError('cannot pin missing checkpoint')
    record={'kind':kind,'slot':str(slot),'checkpoint_hash':digest(value),'reason':reason}
    store.put(task,'checkpoint_pin',digest(record),record)


def publish_checkpoint(store,task,kind,slot,value,*,retire=True):
    """Only publish a resumable root after all its dependencies verify."""
    with checkpoint_write(store,task):
        retain_latest(store,task,kind,slot,candidate=value,verify_only=True)
        store.put(task,kind,slot,value)
        if retire:retain_latest(store,task,kind,slot)


def retain_latest(store,task,kind,slot,*,candidate=None,verify_only=False):
    """Verify complete dependency closure, then retire only obsolete data.

    Uncommitted pieces are deliberately untouched: another writer may still
    need them. Quiescent backup compaction can remove such orphan pieces.
    """
    if mode()=='all' and not verify_only:return
    from skein_store import canonical,digest
    with checkpoint_write(store,task):
        with store.connect() as db:
            db.execute('BEGIN IMMEDIATE')
            def read(address):
                if candidate is not None and address==(task,kind,str(slot)):
                    raw=canonical(candidate)
                    return digest(candidate),raw
                row=db.execute('SELECT o.hash,o.payload FROM skein_bindings b JOIN skein_objects o '
                    'ON o.hash=b.object_hash WHERE b.task=? AND b.kind=? AND b.slot=?',address).fetchone()
                if row is None or hashlib.sha256(row[1].encode()).hexdigest()!=row[0]:
                    raise ValueError('missing or corrupt checkpoint dependency: '+str(address))
                return row[0],row[1]
            def closure(address,seen=None):
                seen=set() if seen is None else seen
                if address in seen:return seen
                seen.add(address)
                k=address[1]
                # Piece payloads are immutable and hash checked without
                # reconstructing a second in-memory frontier.
                if k in ('packed_piece','compact_polynomial_piece','compact_state_piece','laurent_frontier_piece'):
                    if not verify_only:
                        # New pieces were verified before publication; their
                        # bindings/objects are immutable. Retirement needs only
                        # reachability, not a second read of every large blob.
                        row=db.execute('SELECT b.object_hash FROM skein_bindings b JOIN skein_objects o '
                            'ON o.hash=b.object_hash WHERE b.task=? AND b.kind=? AND b.slot=?',address).fetchone()
                        if row is None or row[0]!=address[2]:raise ValueError('missing checkpoint piece')
                        return seen
                    sha,raw=read(address)
                    if address[2]!=sha:raise ValueError('checkpoint piece identity mismatch')
                    return seen
                sha,raw=read(address)
                value=json.loads(raw)
                if k=='packed_commit':
                    if int(address[2])!=value['layer']:raise ValueError('checkpoint layer mismatch')
                    if value.get('representation')=='compact-boundary-v1':
                        if 'chunks' in value:raise ValueError('mixed checkpoint representation')
                        refs=[(task,piece,h) for piece,key in [('compact_polynomial_piece','polynomial_chunks'),
                            ('compact_state_piece','state_chunks')] for h in value[key]]
                    elif 'representation' not in value:refs=[(task,'packed_piece',h) for h in value['chunks']]
                    else:raise ValueError('unknown packed checkpoint format')
                elif k=='checkpoint_commit':
                    ref=(task,'laurent_frontier',address[2]);h,_=read(ref)
                    if h!=value['frontier_sha256']:raise ValueError('checkpoint wrapper mismatch')
                    refs=[ref]
                elif k=='laurent_frontier_index':
                    if address[2]!=sha:raise ValueError('checkpoint index identity mismatch')
                    refs=[]
                    for link in value['children']:
                        if link['kind'] not in ('piece','index'):raise ValueError('unknown frontier link')
                        refs.append((task,'laurent_frontier_'+link['kind'],link['hash']))
                elif k in ('laurent_frontier','laurent_disk_frontier'):
                    if int(address[2])!=value['layer']:raise ValueError('frontier layer mismatch')
                    if value.get('schema')=='laurent-frontier-chunks-v1':
                        if 'chunks' in value:refs=[(task,'laurent_frontier_piece',h) for h in value['chunks']]
                        elif value['root']:
                            link=value['root']
                            if link['kind'] not in ('piece','index'):raise ValueError('unknown frontier link')
                            refs=[(task,'laurent_frontier_'+link['kind'],link['hash'])]
                        else:refs=[]
                    elif 'schema' not in value and 'states' in value:refs=[]
                    else:raise ValueError('unknown Laurent checkpoint format')
                else:raise ValueError('unsupported checkpoint root: '+k)
                for ref in refs:closure(ref,seen)
                return seen
            family={'packed_commit'} if kind=='packed_commit' else FRONTIERS
            if kind not in family:raise ValueError('unsupported retention root')
            requested=(task,kind,str(slot));closure(requested)
            if verify_only:return
            roots=[(task,k,s) for k,s in db.execute('SELECT kind,slot FROM skein_bindings WHERE task=?',(task,)) if k in family]
            pins={json.loads(raw)['checkpoint_hash'] for raw, in db.execute(
                'SELECT o.payload FROM skein_bindings b JOIN skein_objects o ON o.hash=b.object_hash '
                "WHERE b.task=? AND b.kind='checkpoint_pin'",(task,))}
            # A late completion cannot retire a newer checkpoint.
            threshold=max(int(s) for _,k,s in roots if k==kind)
            retired={a for a in roots if int(a[2])<threshold and read(a)[0] not in pins}
            if not retired:return
            keep=set()
            for root in set(roots)-retired:closure(root,keep)
            dead=set()
            for root in retired:closure(root,dead)
            dead-=keep
            hashes={db.execute('SELECT object_hash FROM skein_bindings WHERE task=? AND kind=? AND slot=?',a).fetchone()[0] for a in dead}
            # Transaction records must not assert facts whose checkpoint
            # generation has been retired. Preserve any remaining assertions.
            transactions=[]
            for h,raw in db.execute('SELECT hash,payload FROM skein_transactions'):
                value=json.loads(raw);facts=value['assertions']
                remaining=[a for a in facts if tuple(a[:3]) not in dead]
                if len(remaining)!=len(facts):transactions.append((h,remaining))
            triggers=[]
            for table in ('skein_bindings','skein_objects','skein_transactions'):
                name=table+'_no_delete'
                row=db.execute('SELECT sql FROM sqlite_master WHERE type=\'trigger\' AND name=?',(name,)).fetchone()
                if row:triggers.append(row[0]);db.execute('DROP TRIGGER '+name)
            db.executemany('DELETE FROM skein_bindings WHERE task=? AND kind=? AND slot=?',sorted(dead))
            for h,remaining in transactions:
                db.execute('DELETE FROM skein_transactions WHERE hash=?',(h,))
                if remaining:
                    value={'schema':'skein-fact-transaction-v1','assertions':remaining}
                    db.execute('INSERT OR IGNORE INTO skein_transactions VALUES (?,?)',(digest(value),canonical(value)))
            for h in hashes:
                db.execute('DELETE FROM skein_objects WHERE hash=? AND NOT EXISTS '
                    '(SELECT 1 FROM skein_bindings WHERE object_hash=?)',(h,h))
            for sql in triggers:db.execute(sql)
        # New stores use incremental vacuum; older stores safely reuse freed
        # pages until an explicit offline compaction. No full VACUUM per save.
        with store.connect() as db:
            if db.execute('PRAGMA auto_vacuum').fetchone()[0]==2:
                db.execute('PRAGMA incremental_vacuum').fetchall()
            db.execute('PRAGMA wal_checkpoint(TRUNCATE)').fetchone()
