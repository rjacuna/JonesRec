"""Back up quiescent roots and restore every byte before authorizing disposal.

This tool never starts a computation, deletes a source, or shuts down a host.
The caller stops compute services and supplies roots, a separate workspace,
and an empty restoration directory with enough capacity.
"""
import argparse
import contextlib
import hashlib
import json
import os
from pathlib import Path
import sqlite3
import time

import boto3
from botocore.config import Config
from backup_only import save
from checkpoint_export import S3Objects, check_deadline, export_generation, restore_files


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root',action='append',required=True,help='alias=/absolute/path')
    p.add_argument('--workspace',type=Path,required=True)
    p.add_argument('--restore-to',type=Path,required=True)
    p.add_argument('--bucket',required=True)
    p.add_argument('--prefix',required=True)
    p.add_argument('--deadline',type=float,required=True)
    args=p.parse_args()
    roots={}
    for item in args.root:
        name,location=item.split('=',1)
        if name in roots:raise ValueError('duplicate root alias')
        roots[name]=Path(location).resolve(strict=True)
    if args.restore_to.exists():raise ValueError('restore destination must not exist')
    for proc in Path('/proc').glob('[0-9]*/cmdline'):
        try:argv=proc.read_bytes().split(b'\0')
        except (FileNotFoundError,PermissionError,ProcessLookupError):continue
        if any(a.endswith(b'/dockerd') or a.endswith(b'/supervisor.py') or
               b'/r8a_811_20261017/run' in a for a in argv):
            raise RuntimeError('compute services must be stopped')
    client=boto3.client('s3',region_name='us-west-2',config=Config(
        connect_timeout=5,read_timeout=30,retries={'total_max_attempts':3,'mode':'standard'}))
    objects=S3Objects(client,args.bucket,args.prefix+'/results.chunks')
    status={'state':'exporting','started':time.time(),'computation_restarted':False,
            'bucket':args.bucket,'prefix':args.prefix,
            'roots':{k:str(v) for k,v in roots.items()},'restoration_verified':False}
    last=0
    def progress(event):
        nonlocal last
        check_deadline(args.deadline)
        if time.time()-last<5:return
        last=time.time();status.update(progress=event,updated=last)
        save(args.workspace/'status.json',status)
    def publish():
        save(args.workspace/'status.json',status)
        client.put_object(Bucket=args.bucket,Key=args.prefix+'/verified_backup_status.json',
            Body=json.dumps(status).encode(),ServerSideEncryption='AES256')
    try:
        publish()
        receipt=export_generation(roots,args.workspace/'manifests',objects,
            deadline=args.deadline,chunk_bytes=64*2**20,progress=progress)
        with objects.open(receipt['manifest_key']) as stream:raw=stream.read()
        if hashlib.sha256(raw).hexdigest()!=receipt['manifest_sha256']:
            raise ValueError('downloaded manifest checksum mismatch')
        manifest=json.loads(raw)
        status.update(state='restoring',export=receipt);publish()
        # Destination is created only after export, so it cannot enter its own
        # source manifest when located on the same large data volume.
        restore_files(manifest,args.restore_to,objects.open,progress=progress)
        restored={str(f.relative_to(args.restore_to)) for f in args.restore_to.rglob('*') if f.is_file()}
        expected={r['path'] for r in manifest['files']}
        if restored!=expected:raise ValueError('restored file inventory mismatch')
        databases=[]
        status.update(state='checking_databases');publish()
        for record in manifest['files']:
            check_deadline(args.deadline)
            path=args.restore_to/record['path']
            with path.open('rb') as stream:is_db=stream.read(16)==b'SQLite format 3\x00'
            if not is_db:continue
            with contextlib.closing(sqlite3.connect(path.as_uri()+'?mode=ro',uri=True)) as db:
                if db.execute('PRAGMA quick_check').fetchall()!=[('ok',)]:
                    raise ValueError('restored SQLite integrity check failed: '+record['path'])
            databases.append(record['path'])
            progress({'phase':'sqlite_integrity','path':record['path'],'databases':len(databases)})
        status.update(state='verified',finished=time.time(),restoration_verified=True,
                      restored_files=len(restored),restored_bytes=receipt['source_bytes'],
                      sqlite_databases_verified=databases)
        publish();os.sync();print(json.dumps(status),flush=True)
    except BaseException as error:
        status.update(state='failed',error=repr(error),finished=time.time())
        publish()
        raise


if __name__=='__main__':main()
