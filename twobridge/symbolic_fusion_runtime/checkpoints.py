"""Versioned, streamed structural checkpoints with atomic manifest publication.

Only this trusted producer exports field numerator/denominator pairs. Restore
validates source identity, every chunk hash, schemas and nonzero denominators
before using Sage's unreduced constructor; it never evaluates expression text.
"""
import gzip, hashlib, json, os, signal, time, fcntl
from pathlib import Path
from generic import F, P, L
from sage.all import QQ
from sage.rings.fraction_field_element import FractionFieldElement
STOP=False
REQUEST=False

def signal_handler(sig, frame):
    global STOP, REQUEST
    REQUEST=True
    if sig in (signal.SIGTERM,signal.SIGINT): STOP=True
for sig in (signal.SIGTERM,signal.SIGINT,signal.SIGUSR1): signal.signal(sig,signal_handler)

def canonical(value): return json.dumps(value,sort_keys=True,separators=(',',':')).encode()
def digest_file(path):
    h=hashlib.sha256()
    with open(path,'rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''): h.update(b)
    return h.hexdigest()
def atomic(path,data):
    path=Path(path); path.parent.mkdir(parents=True,exist_ok=True)
    tmp=path.with_name(path.name+'.tmp-'+str(os.getpid())+'-'+str(time.time_ns()))
    try:
        with tmp.open('xb') as f: f.write(data);f.flush();os.fsync(f.fileno())
        os.replace(tmp,path)
        fd=os.open(path.parent,os.O_RDONLY)
        try: os.fsync(fd)
        finally: os.close(fd)
    finally: tmp.unlink(missing_ok=True)

class Lock:
    def __init__(self,path):
        self.f=open(path,'a+')
        try: fcntl.flock(self.f,fcntl.LOCK_EX|fcntl.LOCK_NB)
        except BlockingIOError:
            self.f.close();raise RuntimeError('another coordinator owns '+str(path))
    def close(self):
        if not self.f.closed: fcntl.flock(self.f,fcntl.LOCK_UN);self.f.close()

def encode_poly(poly):
    return [[list(e),str(c.numerator()),str(c.denominator())] for e,c in sorted(poly.dict().items())]
def decode_poly(rows):
    out={};last=None
    for e,n,d in rows:
        if len(e)!=3 or any(type(i)!=int or i<0 for i in e): raise ValueError('invalid monomial')
        e=tuple(e)
        if last is not None and e<=last: raise ValueError('unsorted/duplicate monomial')
        last=e
        c=QQ(int(n))/QQ(int(d))
        if not c: raise ValueError('zero coefficient in sparse polynomial')
        out[e]=c
    return P(out)
def encode_fraction(value):
    value=F(value)
    return [encode_poly(value.numerator()),encode_poly(value.denominator())]
def decode_fraction(pair):
    if not isinstance(pair,list) or len(pair)!=2: raise ValueError('fraction schema')
    n,d=map(decode_poly,pair)
    if not d: raise ValueError('zero denominator')
    # No GCD recomputation: pairs came from exact field elements and are bound
    # to a trusted producer/source manifest and verified content digest.
    return FractionFieldElement(F,n,d,coerce=False,reduce=False)

def labels(value):
    if not isinstance(value,(tuple,list)): raise ValueError('state schema')
    out=[]
    for row in value:
        if len(row)!=3 or any(type(x)!=int for x in row):raise ValueError('label schema')
        out.append(L(*row))
    return tuple(out)

def decode_native_chunk(job):
    path,item=job;path=Path(path)
    if digest_file(path)!=item['sha256']:raise ValueError('checkpoint chunk checksum mismatch')
    pool=[];states=[]
    with gzip.open(path,'rt') as stream:
        for line in stream:
            row=json.loads(line)
            if row[0]=='c':
                if row[1]!=len(pool):raise ValueError('coefficient ID order')
                n,d=map(decode_poly,row[2])
                if not d:raise ValueError('zero denominator')
                pool.append((n,d))
            elif row[0]=='s':
                if not 0<=row[2]<len(pool):raise ValueError('coefficient ID')
                states.append((tuple(tuple(v) for v in labels(row[1])),row[2]))
            else:raise ValueError('checkpoint record')
    if len(states)!=item['rows']:raise ValueError('checkpoint row count mismatch')
    return states,pool

def parallel_native_rows(store,head,workers):
    from concurrent.futures import ProcessPoolExecutor
    from collections import deque
    import multiprocessing
    # One chunk per worker in flight; parent performs no fraction normalization.
    jobs=iter((str(store.path/item['file']),item) for item in head['chunks'])
    completed=0
    with ProcessPoolExecutor(workers,mp_context=multiprocessing.get_context('spawn')) as executor:
        queue=deque();done=False
        while queue or not done:
            while not done and len(queue)<workers:
                try:queue.append(executor.submit(decode_native_chunk,next(jobs)))
                except StopIteration:done=True
            if queue:
                states,coefficients=queue.popleft().result()
                completed+=1
                if completed%32==0:print(json.dumps({'phase':'checkpoint_restore_chunks','completed':completed,'total':len(head['chunks']),'workers':workers}),flush=True)
                values=[FractionFieldElement(F,n,d,coerce=False,reduce=False) for n,d in coefficients]
                for state,index in states:yield tuple(L(*v) for v in state),values[index]

class Store:
    def __init__(self,path,pin,chunk_rows=128,lock=True):
        self.path=Path(path);self.path.mkdir(parents=True,exist_ok=True)
        self.lock=Lock(self.path/'coordinator.lock') if lock else None
        self.pin=pin;self.identity=hashlib.sha256(canonical(pin)).hexdigest()
        self.last={};self.resumed=[];self.chunk_rows=chunk_rows
        target=self.path/'identity.json'
        if target.exists():
            if json.loads(target.read_text())!=pin:
                if self.lock:self.lock.close()
                raise ValueError('checkpoint source/runtime identity changed')
        else:atomic(target,canonical(pin))
        if self.lock:self.sweep_orphans()
    def sweep_orphans(self):
        # Exclusive coordinator lock makes reachability collection safe.
        heads=[json.loads(p.read_text()) for p in self.path.glob('*.head.json')]
        for stored_head in heads:self._verify_manifest(stored_head)
        live={c['file'] for head in heads for c in head['chunks']}
        for path in self.path.glob('*.jsonl.gz'):
            if path.name not in live:path.unlink()
        for path in self.path.glob('*.tmp-*'):path.unlink(missing_ok=True)
    def close(self):
        if self.lock:self.lock.close()
    def _head(self,key):return self.path/(key+'.head.json')
    def _verify_manifest(self,head):
        unsigned={k:v for k,v in head.items() if k!='manifest_sha256'}
        if hashlib.sha256(canonical(unsigned)).hexdigest()!=head.get('manifest_sha256'):raise ValueError('checkpoint manifest checksum mismatch')
        if head.get('schema')!='fusion-structural-v2' or head.get('identity')!=self.identity:raise ValueError('checkpoint identity/schema mismatch')
    def _verify(self,head):
        self._verify_manifest(head)
        for item in head['chunks']:
            name=item['file']
            if Path(name).name!=name:raise ValueError('invalid chunk path')
            if digest_file(self.path/name)!=item['sha256']:raise ValueError('checkpoint chunk checksum mismatch')
    def iter_rows(self,head):
        self._verify(head)
        for item in head['chunks']:
            count=0;pool={}
            with gzip.open(self.path/item['file'],'rt') as f:
                for line in f:
                    row=json.loads(line)
                    if row[0]=='c':
                        if row[1] in pool:raise ValueError('duplicate coefficient ID')
                        pool[row[1]]=decode_fraction(row[2])
                    elif row[0]=='s':
                        if row[2] not in pool:raise ValueError('unresolved coefficient ID')
                        count+=1;yield labels(row[1]),pool[row[2]]
                    else:raise ValueError('unknown checkpoint record')
            if count!=item['rows']:raise ValueError('checkpoint row count mismatch')
    def seed_prefix(self,source,target,witness):
        """Publish a same-store immutable raw frontier reference, without decoding."""
        source_path=self._head(source)
        if not source_path.exists():return False
        head=json.loads(source_path.read_text());self._verify(head)
        if head['payload']!='states' or head['meta'].get('index')!=witness['events']:return False
        target_path=self._head(target)
        if target_path.exists():
            prior=json.loads(target_path.read_text());self._verify_manifest(prior)
            if prior['meta']['index']>=witness['events']:return False
        import copy
        copied=copy.deepcopy(head);copied['meta'].update(complete=witness['complete'],prefix_witness=witness)
        copied.pop('manifest_sha256');copied['manifest_sha256']=hashlib.sha256(canonical(copied)).hexdigest()
        self._verify_manifest(copied);atomic(target_path,canonical(copied));return True

    def load(self,key):
        if not self._head(key).exists():return None
        head=json.loads(self._head(key).read_text());out=dict(head['meta'])
        rows={}
        workers=int(os.environ.get('FUSION_RESTORE_WORKERS','1'))
        self._verify_manifest(head)
        iterator=parallel_native_rows(self,head,workers) if workers>1 and len(head['chunks'])>=workers else self.iter_rows(head)
        for state,co in iterator:
            if state in rows:raise ValueError('duplicate checkpoint state')
            rows[state]=co
        if len(rows)!=head['rows']:raise ValueError('checkpoint total mismatch')
        out['states']=rows
        if head.get('payload')=='weights':out['weights']={state[0]:c for state,c in rows.items()};out.pop('states')
        self.resumed.append(key);return out
    def save(self,key,obj):
        rows=obj.get('states');payload='states'
        if rows is None:rows={(label,):co for label,co in obj.get('weights',{}).items()};payload='weights'
        meta={k:v for k,v in obj.items() if k not in ('states','weights')}
        return self.save_rows(key,iter(rows.items()),meta,payload)
    def save_rows(self,key,rows,meta,payload='states'):
        old=json.loads(self._head(key).read_text()) if self._head(key).exists() else None
        chunks=[];total=0;count=0;pool={};handle=None;rawfile=None;tmp=None;uncompressed=0
        def finish_chunk():
            nonlocal handle,rawfile,tmp,count,total,pool,uncompressed
            if handle is None:return
            handle.close();rawfile.flush();os.fsync(rawfile.fileno());rawfile.close()
            sha=digest_file(tmp);name=sha+'.jsonl.gz';path=self.path/name
            if path.exists():tmp.unlink()
            else:os.replace(tmp,path)
            if digest_file(path)!=sha:raise ValueError('chunk write/readback mismatch')
            chunks.append({'file':name,'sha256':sha,'rows':count})
            total+=count;count=0;pool={};handle=None;uncompressed=0
        try:
            for state,co in rows:
                if handle is None:
                    tmp=self.path/('chunk.tmp-'+str(os.getpid()))
                    rawfile=tmp.open('xb');handle=gzip.GzipFile(fileobj=rawfile,mode='wb',compresslevel=1,mtime=0)
                encoded=encode_fraction(co);token=canonical(encoded)
                if token not in pool:
                    pool[token]=len(pool);record=canonical(['c',pool[token],encoded])+b'\n'
                    handle.write(record);uncompressed+=len(record)
                record=canonical(['s',[list(v) for v in state],pool[token]])+b'\n'
                handle.write(record);uncompressed+=len(record);count+=1
                if count>=self.chunk_rows or uncompressed>=4*1024**2:finish_chunk()
            finish_chunk()
        finally:
            if handle is not None:handle.close()
            if rawfile is not None and not rawfile.closed:rawfile.close()
            if tmp is not None:tmp.unlink(missing_ok=True)
        head={'schema':'fusion-structural-v2','identity':self.identity,'producer':'exact-sage-field-pairs-v1','payload':payload,'chunks':chunks,'rows':total,'meta':meta}
        head['manifest_sha256']=hashlib.sha256(canonical(head)).hexdigest()
        self._verify(head)
        # head is published only after every payload has survived readback.
        atomic(self._head(key),canonical(head));self.last[key]=time.monotonic()
        if old:
            # Different phases can share chunks. Never collect another head's data.
            heads=[json.loads(p.read_text()) for p in self.path.glob('*.head.json')]
            for stored_head in heads:self._verify_manifest(stored_head)
            live={c['file'] for head in heads for c in head['chunks']}
            for item in old.get('chunks',[]):
                if item['file'] not in live:(self.path/item['file']).unlink(missing_ok=True)
        return head

class Results:
    def __init__(self,path,identity):
        self.path=Path(path);self.path.mkdir(parents=True,exist_ok=True);self.identity=identity
    def save(self,name,value,parents=None):
        data=canonical(value);target=self.path/name
        receipt={'schema':1,'identity':self.identity,'sha256':hashlib.sha256(data).hexdigest(),'parents':parents or {}}
        if target.exists() and not target.with_name(name+'.receipt.json').exists():
            if target.read_bytes()!=data:raise ValueError('uncommitted result conflicts with recomputation')
            atomic(target.with_name(name+'.receipt.json'),canonical(receipt));return
        if target.exists():
            existing=self.load(name,parents)
            if canonical(existing)!=data:raise ValueError('immutable result conflict')
            return
        atomic(target,data)
        if digest_file(target)!=receipt['sha256']:raise ValueError('result write/readback mismatch')
        atomic(target.with_name(name+'.receipt.json'),canonical(receipt))
    def load(self,name,parents=None,validate=None):
        target=self.path/name
        receipt=json.loads(target.with_name(name+'.receipt.json').read_text())
        if receipt.get('identity')!=self.identity or receipt.get('parents')!=(parents or {}):raise ValueError('result dependency mismatch')
        if digest_file(target)!=receipt.get('sha256'):raise ValueError('result checksum mismatch')
        obj=json.loads(target.read_text())
        if validate:validate(obj)
        return obj

    def prune_recomputable_cache(self,limit_bytes=256*1024**2):
        files=sorted(self.path.glob('*.json'),key=lambda p:p.stat().st_mtime_ns)
        files=[p for p in files if not p.name.endswith('.receipt.json')]
        total=sum(p.stat().st_size for p in files)
        for p in files:
            if total<=limit_bytes:break
            total-=p.stat().st_size
            # Cache chunks are optional acceleration, not committed frontiers.
            p.with_name(p.name+'.receipt.json').unlink(missing_ok=True);p.unlink(missing_ok=True)
