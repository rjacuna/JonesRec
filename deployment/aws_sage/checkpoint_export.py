"""Bounded-memory, content-addressed export of a quiescent computation tree.

Writers must be stopped before export. The manifest is published last; partial
uploads are reusable but never a completed generation. No credentials stored.
"""
import contextlib
import base64
import hashlib
import json
import os
from pathlib import Path
import sqlite3
import tempfile
import time


def file_sha256(path):
    with Path(path).open('rb') as stream:
        digest=hashlib.sha256()
        while block:=stream.read(1024*1024):digest.update(block)
        return digest.hexdigest()


def check_deadline(deadline):
    if deadline is not None and time.time()>=deadline:
        raise TimeoutError('export deadline reached; committed local work retained')


def is_recomputable_path(path):
    """Only known runtime scratch trees, never durable actor checkpoints."""
    parts=Path(path).parts
    return '.jonesrec-ipc' in parts or any(
        a=='resident' and b=='shuffle' for a,b in zip(parts,parts[1:]))


class S3Objects:
    """Single-part checksum-verified objects; client supplied by supervisor."""
    def __init__(self,client,bucket,prefix):
        self.client,self.bucket,self.prefix=client,bucket,prefix.rstrip('/')+'/'
    @contextlib.contextmanager
    def open(self,key):
        response=self.client.get_object(Bucket=self.bucket,Key=self.prefix+key)
        with contextlib.closing(response['Body']) as body:yield body
    def _put_if_absent(self,stream,**params):
        """Keep conditional writes atomic even with pre-2024 botocore models.

        Older SDKs reject the IfNoneMatch keyword before making a request.
        Their documented before-call hook can still add the HTTP header
        before signing. Scope the hook to this exact body, so unrelated PUTs
        on a shared client are unaffected, and always unregister it.
        """
        shape=self.client.meta.service_model.operation_model('PutObject').input_shape
        if 'IfNoneMatch' in shape.members:
            return self.client.put_object(Body=stream,IfNoneMatch='*',**params)
        def add_condition(params,**kwargs):
            if params.get('body') is stream:
                params['headers']['If-None-Match']='*'
        event='before-call.s3.PutObject'
        events=self.client.meta.events
        events.register(event,add_condition)
        try:
            return self.client.put_object(Body=stream,**params)
        finally:
            events.unregister(event,add_condition)
    def put(self,path,key,sha256,deadline=None):
        check_deadline(deadline);key=self.prefix+key
        try:
            old=self.client.head_object(Bucket=self.bucket,Key=key,ChecksumMode='ENABLED')
        except self.client.exceptions.ClientError as error:
            if error.response.get('Error',{}).get('Code') not in ('404','NoSuchKey','NotFound'):raise
        else:
            if old['ContentLength']==path.stat().st_size and old.get('ChecksumSHA256')==base64.b64encode(bytes.fromhex(sha256)).decode():return
            raise ValueError('immutable remote object conflict: '+key)
        check_deadline(deadline)
        checksum=base64.b64encode(bytes.fromhex(sha256)).decode()
        # Chunks are <=64 MiB. A single-part PUT keeps the SHA-256 checksum
        # directly comparable; multipart checksums have different semantics.
        try:
            with path.open('rb') as stream:
                self._put_if_absent(stream,Bucket=self.bucket,Key=key,
                    ContentLength=path.stat().st_size,ChecksumSHA256=checksum,ServerSideEncryption='AES256')
        except self.client.exceptions.ClientError as error:
            # Another exporter may have won the race after our HEAD. Never
            # overwrite it; verify the winner below before accepting it.
            if error.response.get('Error',{}).get('Code') not in ('412','PreconditionFailed'):raise
        check_deadline(deadline)
        result=self.client.head_object(Bucket=self.bucket,Key=key,ChecksumMode='ENABLED')
        if result['ContentLength']!=path.stat().st_size or result.get('ChecksumSHA256')!=checksum:
            raise ValueError('remote checksum/size verification failed: '+key)


def export_generation(roots,workspace,objects,*,deadline=None,chunk_bytes=8*2**20,progress=None):
    """Upload quiescent roots incrementally, at most one chunk in RAM/disk.

    SQLite WAL is checkpointed after writers stop; WAL/SHM sidecars are not
    separately exported. This avoids a database-sized temporary copy. Caller
    retains local EBS; mathematical records are not modified.
    """
    if chunk_bytes<1 or chunk_bytes>64*2**20:raise ValueError('chunk size must be 1 byte through 64 MiB')
    workspace=Path(workspace);workspace.mkdir(parents=True,exist_ok=True)
    records=[];processed=0
    with tempfile.TemporaryDirectory(prefix='export-',dir=workspace) as temp:
        temp=Path(temp)
        for alias,root in sorted(roots.items()):
            if not alias or Path(alias).name!=alias:raise ValueError('invalid root alias')
            root=Path(root).resolve()
            if workspace.resolve().is_relative_to(root):raise ValueError('export workspace must be outside exported roots')
            for path in sorted(root.rglob('*')):
                if is_recomputable_path(path.relative_to(root)):continue
                check_deadline(deadline)
                if path.is_symlink():raise ValueError('symlinks are not supported in exports')
                if not path.is_file():continue
                if path.name.endswith(('-wal','-shm')) and Path(str(path)[:-4]).exists():continue
                source=path
                with path.open('rb') as probe:is_sqlite=probe.read(16)==b'SQLite format 3\x00'
                if is_sqlite:
                    with contextlib.closing(sqlite3.connect(path.as_uri()+'?mode=rw',uri=True,timeout=5)) as db:
                        busy,_,_=db.execute('PRAGMA wal_checkpoint(TRUNCATE)').fetchone()
                        if busy:raise RuntimeError('SQLite still busy; stop writers before exporting')
                before=source.stat();digest=hashlib.sha256();chunks=[];size=0
                with source.open('rb') as stream:
                    while data:=stream.read(chunk_bytes):
                        check_deadline(deadline);digest.update(data);size+=len(data)
                        sha=hashlib.sha256(data).hexdigest();chunk=temp/'chunk'
                        with chunk.open('wb') as out:out.write(data)
                        key='chunks/'+sha
                        objects.put(chunk,key,sha,deadline)
                        processed+=len(data)
                        if progress:progress({'phase':'export','path':alias+'/'+str(path.relative_to(root)),
                                              'bytes':processed,'files':len(records)})
                        chunks.append({'key':key,'bytes':len(data),'sha256':sha})
                        chunk.unlink()
                after=source.stat()
                if (before.st_size,before.st_mtime_ns)!=(after.st_size,after.st_mtime_ns):
                    raise ValueError('export source changed; quiesce writers before retry')
                records.append({'path':alias+'/'+str(path.relative_to(root)),'bytes':size,
                    'sha256':digest.hexdigest(),'chunks':chunks})
        manifest={'schema':'jonesrec-chunked-export-v1','files':records}
        raw=json.dumps(manifest,sort_keys=True,separators=(',',':')).encode()
        sha=hashlib.sha256(raw).hexdigest();manifest_path=workspace/(sha+'.json')
        # Same content has the same path; differing generations never overwrite.
        if manifest_path.exists() and manifest_path.read_bytes()!=raw:raise ValueError('manifest conflict')
        if not manifest_path.exists():
            with manifest_path.open('xb') as out:out.write(raw);out.flush();os.fsync(out.fileno())
        objects.put(manifest_path,'manifests/'+sha+'.json',sha,deadline)
        return {'schema':manifest['schema'],'manifest_key':'manifests/'+sha+'.json',
            'manifest_sha256':sha,'file_count':len(records),'source_bytes':sum(r['bytes'] for r in records),
            'local_durable':True,'remote_verified':True}


def restore_files(manifest,destination,open_chunk,*,progress=None):
    """Restore verified files atomically. open_chunk(key) returns a context manager."""
    if manifest.get('schema')!='jonesrec-chunked-export-v1':raise ValueError('unsupported export schema')
    destination=Path(destination).resolve();destination.mkdir(parents=True,exist_ok=True)
    processed=0;completed=0
    for record in manifest['files']:
        relative=Path(record['path'])
        if relative.is_absolute() or '..' in relative.parts:raise ValueError('unsafe manifest path')
        target=destination/relative
        target.parent.mkdir(parents=True,exist_ok=True)
        if not target.parent.resolve().is_relative_to(destination):raise ValueError('restore path escaped destination')
        if target.exists():
            if target.is_symlink() or target.stat().st_size!=record['bytes'] or file_sha256(target)!=record['sha256']:
                raise ValueError('immutable restore conflict')
            processed+=record['bytes'];completed+=1
            if progress:progress({'phase':'restore','path':record['path'],'bytes':processed,'files':completed})
            continue
        fd,temp=tempfile.mkstemp(prefix='.restore-',dir=target.parent)
        try:
            digest=hashlib.sha256();size=0
            with os.fdopen(fd,'wb') as out:
                for chunk in record['chunks']:
                    if chunk['key']!='chunks/'+chunk['sha256'] or len(chunk['sha256'])!=64 or any(c not in '0123456789abcdef' for c in chunk['sha256']):raise ValueError('invalid chunk identity')
                    hashed=hashlib.sha256();count=0
                    with open_chunk(chunk['key']) as stream:
                        while data:=stream.read(1024*1024):
                            count+=len(data)
                            if count>chunk['bytes']:raise ValueError('chunk exceeds recorded size')
                            hashed.update(data);digest.update(data);out.write(data)
                            processed+=len(data)
                            if progress:progress({'phase':'restore','path':record['path'],
                                                  'bytes':processed,'files':completed})
                    if count!=chunk['bytes'] or hashed.hexdigest()!=chunk['sha256']:
                        raise ValueError('chunk checksum mismatch')
                    size+=count
                if size!=record['bytes'] or digest.hexdigest()!=record['sha256']:raise ValueError('file checksum mismatch')
                out.flush();os.fsync(out.fileno())
            os.link(temp,target)
            descriptor=os.open(target.parent,os.O_RDONLY)
            try:os.fsync(descriptor)
            finally:os.close(descriptor)
            completed+=1
        finally:Path(temp).unlink(missing_ok=True)


def _run_to_file(function,args,path):
    try:result={'ok':True,'result':function(*args)}
    except Exception as error:result={'ok':False,'error':repr(error)}
    Path(path).write_text(json.dumps(result))


def run_bounded(function,args,deadline):
    """Spawn an export worker; network retries cannot hold the VM indefinitely."""
    import multiprocessing
    with tempfile.TemporaryDirectory(prefix='jonesrec-export-receipt-') as folder:
        receipt=Path(folder)/'receipt.json'
        process=multiprocessing.get_context('spawn').Process(target=_run_to_file,args=(function,args,str(receipt)))
        remaining=deadline-time.time()
        if remaining<=0:raise TimeoutError('export deadline reached before launch')
        process.start()
        try:
            process.join(max(0,deadline-time.time()))
            if process.is_alive():
                process.terminate();process.join(2)
                if process.is_alive():process.kill();process.join(2)
                raise TimeoutError('export worker exceeded deadline; local work retained')
            if process.exitcode!=0 or not receipt.exists():raise RuntimeError('export worker exited without receipt')
            result=json.loads(receipt.read_text())
            if not result['ok']:raise RuntimeError(result['error'])
            return result['result']
        finally:
            if process.is_alive():process.terminate();process.join(2)
