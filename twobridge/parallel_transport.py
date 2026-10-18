"""Private, transient process-result transport, never a certificate format.

Only objects produced by this process's fork workers may be unpickled here.
Persistent mathematical data remains in the immutable Store format.
"""
from dataclasses import dataclass
import hashlib
import os
from pathlib import Path
import pickle
import tempfile

@dataclass(frozen=True)
class SpilledResult:
    path: str
    size: int
    sha256: str

class SpillWriter:
    def __init__(self, directory, threshold):
        self.directory=directory;self.threshold=threshold
        self.buffer=bytearray();self.file=None;self.path=None
        self.size=0;self.hash=hashlib.sha256()
    def write(self, data):
        self.size+=len(data);self.hash.update(data)
        if self.file is None and len(self.buffer)+len(data)>self.threshold:
            fd,self.path=tempfile.mkstemp(prefix='result-',dir=self.directory)
            self.file=os.fdopen(fd,'wb');self.file.write(self.buffer);self.buffer.clear()
        if self.file is None:self.buffer.extend(data)
        else:self.file.write(data)
        return len(data)
    def finish(self):
        if self.file is None:return None
        self.file.close();self.file=None
        return SpilledResult(self.path,self.size,self.hash.hexdigest())
    def abort(self):
        if self.file is not None:self.file.close()
        if self.path is not None:Path(self.path).unlink(missing_ok=True)

def spill(value,directory,threshold):
    writer=SpillWriter(directory,threshold)
    try:
        pickle.dump(value,writer,protocol=4)
        reference=writer.finish()
        return value if reference is None else reference
    except BaseException:
        writer.abort();raise

def restore(reference,directory):
    path=Path(reference.path)
    if path.parent.resolve()!=Path(directory).resolve() or path.is_symlink():
        raise ValueError('result reference escaped private transport directory')
    try:
        with path.open('rb') as f:
            size=os.fstat(f.fileno()).st_size
            if size!=reference.size:raise ValueError('result transport size mismatch')
            digest=hashlib.file_digest(f,'sha256').hexdigest()
            if digest!=reference.sha256:raise ValueError('result transport hash mismatch')
            f.seek(0);value=pickle.load(f)
            if f.read(1):raise ValueError('trailing result transport bytes')
            return value
    finally:path.unlink(missing_ok=True)
