"""Read-only progress and portable result export for the 8_11 slide family."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import sqlite3
import uuid


def export_atomic(target, raw):
    """Publish complete durable bytes without exposing an interrupted export."""
    target=Path(target)
    temp=target.with_name(target.name+'.'+uuid.uuid4().hex+'.tmp')
    try:
        with temp.open('xb') as out:
            out.write(raw);out.flush();os.fsync(out.fileno())
        try:os.link(temp,target)
        except FileExistsError:
            if target.read_bytes()!=raw:
                raise ValueError('immutable export conflict; choose a new path')
        fd=os.open(target.parent,os.O_RDONLY)
        try:os.fsync(fd)
        finally:os.close(fd)
    finally:
        temp.unlink(missing_ok=True)


def inspect(path):
    with sqlite3.connect(Path(path).resolve().as_uri()+'?mode=ro',uri=True) as db:
        families=db.execute("SELECT b.task,o.payload FROM skein_bindings b JOIN skein_objects o ON o.hash=b.object_hash WHERE b.kind='family'").fetchall()
        reports=[]
        for family,payload in families:
            definition=json.loads(payload)
            records=[]
            for _,text in db.execute("SELECT b.slot,o.payload FROM skein_bindings b JOIN skein_objects o ON o.hash=b.object_hash WHERE b.task=? AND b.kind='slide'",(family,)):
                binding=json.loads(text)
                result_text=db.execute("SELECT o.payload FROM skein_bindings b JOIN skein_objects o ON o.hash=b.object_hash WHERE b.task=? AND b.kind='result' AND b.slot='0'",(binding['task'],)).fetchone()[0]
                if hashlib.sha256(result_text.encode()).hexdigest()!=binding['result_sha256']:
                    raise ValueError('result content hash mismatch')
                result=json.loads(result_text)
                records.append(dict(binding,result=result))
            reports.append({'family':family,'required_slides':52,'completed_slides':len(records),
                'complete':len(records)==52,'records':sorted(records,key=lambda r:(r['core_power'],r['diagram'])),
                'sources':definition['sources'],'inputs':definition['inputs'],'annihilation_started':False})
        return reports


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--store',default='out/preparation_811_packed/family.sqlite')
    p.add_argument('--family')
    p.add_argument('--export')
    args=p.parse_args();reports=inspect(args.store)
    if args.family:
        reports=[r for r in reports if r['family']==args.family]
        if not reports:raise ValueError('family not found')
    if args.export:
        raw=gzip.compress(json.dumps(reports,sort_keys=True).encode(),mtime=0)
        target=Path(args.export)
        # Explicit immutable export: rerunning may verify the same bytes, but
        # cannot silently replace a different report snapshot.
        export_atomic(target,raw)
    for report in reports:
        print(json.dumps({'family':report['family'],'completed':report['completed_slides'],
            'required':52,'records':[(r['diagram'],r['core_power'],
                {k:r['result'][k] for k in ['kernel','packed_updates','template_updates',
                    'final_scalar_updates','peak_digit_capacity','total_updates_including_templates',
                    'peak_frontier_monomial_slots'] if k in r['result']}) for r in report['records']]}))

if __name__=='__main__':main()
