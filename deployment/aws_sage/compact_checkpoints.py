"""Copy only latest committed frontiers into a new immutable skein store.

Sources are read-only. Incomplete/orphan pieces and historical frontiers are
not copied. Every retained object hash is checked; checkpoint manifests are
published only after their complete dependency set has been copied.
"""
import argparse
import contextlib
import hashlib
import json
import os
from pathlib import Path
import sqlite3

from skein_store import Store

PIECES={'packed_piece','compact_polynomial_piece','compact_state_piece'}


def compact_store(source,target):
    source=Path(source).resolve();target=Path(target).resolve()
    if target.exists():raise FileExistsError(target)
    target.parent.mkdir(parents=True,exist_ok=True)
    partial=target.with_name(target.name+'.partial')
    if partial.exists():raise FileExistsError(partial)
    with contextlib.closing(sqlite3.connect(source.as_uri()+'?mode=ro',uri=True)) as db:
        bindings={(t,k,s):h for t,k,s,h in db.execute(
            'SELECT task,kind,slot,object_hash FROM skein_bindings')}
        def payload(address):
            if address not in bindings:raise ValueError('missing checkpoint dependency: '+str(address))
            row=db.execute('SELECT payload FROM skein_objects WHERE hash=?',(bindings[address],)).fetchone()
            if row is None or hashlib.sha256(row[0].encode()).hexdigest()!=bindings[address]:
                raise ValueError('corrupt checkpoint dependency: '+str(address))
            return row[0]
        latest={}
        for address in bindings:
            task,kind,slot=address
            if kind.endswith('_commit') and kind!='packed_commit':
                raise ValueError('unsupported checkpoint format: '+kind)
            if kind=='packed_commit':
                if task not in latest or int(slot)>int(latest[task][2]):latest[task]=address
        keep={a for a in bindings if a[1] not in PIECES|{'packed_commit'} and a[0]!='imported-events'}
        checkpoints=[]
        for task,address in sorted(latest.items()):
            meta=json.loads(payload(address));layer=int(address[2])
            if meta['layer']!=layer:raise ValueError('checkpoint layer mismatch')
            if 'representation' in meta:
                if meta['representation']!='compact-boundary-v1' or 'chunks' in meta:
                    raise ValueError('unsupported compact checkpoint')
                dependencies=[(task,kind,sha) for kind,key in
                    [('compact_polynomial_piece','polynomial_chunks'),('compact_state_piece','state_chunks')]
                    for sha in meta[key]]
            elif 'chunks' in meta:
                dependencies=[(task,'packed_piece',sha) for sha in meta['chunks']]
            else:raise ValueError('checkpoint has no supported dependencies')
            for dep in dependencies:
                if dep not in bindings or bindings[dep]!=dep[2]:
                    raise ValueError('missing or misidentified piece: '+str(dep))
            keep.update(dependencies);keep.add(address)
            checkpoints.append({'task':task,'layer':layer,'commit_hash':bindings[address],
                                'dependency_count':len(dependencies),'states':meta['states']})
        out=Store(partial)
        commits=set(latest.values())
        with out.session():
            pending=[];size=0
            for address in sorted(keep-commits)+sorted(commits):
                text=payload(address)
                if pending and (size+len(text)>8*2**20 or address in commits):
                    out.transact([],_encoded=pending);pending=[];size=0
                pending.append((*address,text));size+=len(text)
            if pending:out.transact([],_encoded=pending)
        with contextlib.closing(sqlite3.connect(partial)) as check:
            if check.execute('PRAGMA quick_check').fetchall()!=[('ok',)]:raise ValueError('compact store integrity failure')
            if check.execute('PRAGMA foreign_key_check').fetchall():raise ValueError('compact store missing objects')
            actual={(t,k,s):h for t,k,s,h in check.execute('SELECT task,kind,slot,object_hash FROM skein_bindings')}
            if actual!={a:bindings[a] for a in keep}:raise ValueError('retained bindings changed')
            check.execute('PRAGMA wal_checkpoint(TRUNCATE)')
            check.execute('PRAGMA journal_mode=DELETE')
        os.rename(partial,target)
        fd=os.open(target.parent,os.O_RDONLY)
        try:os.fsync(fd)
        finally:os.close(fd)
        return {'source':str(source),'target':str(target),'source_bytes':source.stat().st_size,
                'compact_bytes':target.stat().st_size,'retained_bindings':len(keep),
                'discarded_bindings':len(bindings)-len(keep),'checkpoints':checkpoints,
                'source_modified':False,'identical_retained_object_hashes':True}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path);p.add_argument('target',type=Path)
    a=p.parse_args();print(json.dumps(compact_store(a.source,a.target)))


if __name__=='__main__':main()
