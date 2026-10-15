"""Verified, reversible compression of quiescent completed checkpoint stores."""
from contextlib import contextmanager
import fcntl,gzip,hashlib,json,os,tempfile,uuid
from pathlib import Path
from skein_store import Store


def _paths(path):
    path=Path(path);return path,Path(str(path)+'.gz'),Path(str(path)+'.archive.json')


def _sync_directory(path):
    fd=os.open(Path(path).parent,os.O_RDONLY)
    try:os.fsync(fd)
    finally:os.close(fd)


def _file_hash(path):
    h=hashlib.sha256()
    with Path(path).open('rb') as source:
        while block:=source.read(1024*1024):h.update(block)
    return h.digest()


def _publish(path,data):
    temp=Path(str(path)+'.'+uuid.uuid4().hex+'.tmp')
    with temp.open('xb') as f:f.write(data);f.flush();os.fsync(f.fileno())
    try:os.link(temp,path)
    except FileExistsError:
        if path.read_bytes()!=data:raise ValueError('immutable archive metadata conflict')
    finally:temp.unlink()
    _sync_directory(path)


def _unpack(path,target):
    path,archive,receipt=_paths(path);meta=json.loads(receipt.read_text());h=hashlib.sha256();size=0
    with gzip.open(archive,'rb') as source,Path(target).open('xb') as out:
        while block:=source.read(1024*1024):h.update(block);size+=len(block);out.write(block)
        out.flush();os.fsync(out.fileno())
    if h.hexdigest()!=meta['sha256'] or size!=meta['bytes']:raise ValueError('checkpoint archive corruption')
    return meta


def compress_completed(path):
    path,archive,receipt=_paths(path)
    with Path(str(path)+'.restore.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        if not path.exists():
            if not archive.exists() or not receipt.exists():raise FileNotFoundError(path)
            return json.loads(receipt.read_text())
        if Path(str(path)+'-wal').exists():raise ValueError('checkpoint store has an active WAL')
        before=path.stat();h=hashlib.sha256();size=0;temp=Path(str(archive)+'.'+uuid.uuid4().hex+'.tmp')
        with path.open('rb') as source,temp.open('xb') as raw:
            with gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0,compresslevel=1) as out:
                while block:=source.read(1024*1024):h.update(block);size+=len(block);out.write(block)
            raw.flush();os.fsync(raw.fileno())
        check=hashlib.sha256();decoded=0
        with gzip.open(temp,'rb') as source:
            while block:=source.read(1024*1024):check.update(block);decoded+=len(block)
        after=path.stat()
        if check.digest()!=h.digest() or decoded!=size:raise ValueError('archive round-trip mismatch')
        if (before.st_ino,before.st_size,before.st_mtime_ns)!=(after.st_ino,after.st_size,after.st_mtime_ns):raise ValueError('store changed during archive')
        meta={'schema':'verified-checkpoint-archive-v1','sha256':h.hexdigest(),'bytes':size,'compressed_bytes':temp.stat().st_size}
        if archive.exists():
            if _file_hash(archive)!=_file_hash(temp):raise ValueError('existing archive conflict')
            if receipt.exists() and json.loads(receipt.read_text())!=meta:raise ValueError('existing archive receipt conflict')
            temp.unlink()
        else:os.link(temp,archive);temp.unlink()
        _publish(receipt,(json.dumps(meta,sort_keys=True)+'\n').encode())
        # Delete only after a verified compressed copy and durable receipt exist.
        path.unlink()
        _sync_directory(path)
        return meta


def restore_store(path):
    path,archive,receipt=_paths(path)
    with Path(str(path)+'.restore.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        if path.exists():return path
        temp=Path(str(path)+'.'+uuid.uuid4().hex+'.tmp')
        try:
            _unpack(path,temp)
            os.link(temp,path)
        finally:temp.unlink(missing_ok=True)
        _sync_directory(path)
    return path


@contextmanager
def read_store(path):
    """Read an archived history without permanently expanding it on disk."""
    path=Path(path)
    with Path(str(path)+'.restore.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_SH)
        if path.exists():yield Store(path);return
        with tempfile.TemporaryDirectory(prefix='prepared-checkpoint-') as folder:
            target=Path(folder)/'history.sqlite';_unpack(path,target);yield Store(target)
