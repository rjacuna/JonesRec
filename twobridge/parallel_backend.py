"""Bounded fork-process execution for exact Sage work.

Fork preserves coefficient parents; workers never share writable databases.
Nested maps run locally, enforcing one global process budget. Mathematical
identities do not depend on worker count, completion order, or wall clocks.
"""
import contextlib
import concurrent.futures as futures
import contextvars
import hashlib
import marshal
import multiprocessing as mp
import os
import pickle
import traceback
import signal
import tempfile
from parallel_transport import SpilledResult, spill, restore
from pathlib import Path
from types import CodeType

_CONFIG = contextvars.ContextVar('parallel_config', default=(1, frozenset()))
_DATABASE = contextvars.ContextVar('parallel_database', default=None)
_CHILD = False
_FUNCTION = None
_SHARDS = {}
_JOB = None
_ROUTING = True
_TRANSPORT = None
_LIMITS = contextvars.ContextVar('parallel_limits', default=(64*2**20, 2**20))
STAGES = frozenset(('columns', 'slides', 'moments', 'frontier', 'primes',
                    'ore-products', 'ore-updates', 'exact-checks', 'interpolation', 'bilinear', 'reconstruction'))


def diagram_schedule(items, estimates=None):
    """Largest estimated diagram first; core power is the deterministic fallback.

    Scheduling never defines matrix column order. Callers retain their original
    labels for reduction. Estimates are saved arithmetic counts, not timings.
    """
    estimates={} if estimates is None else estimates
    return sorted(items,key=lambda item:-estimates.get(item,item[1]))


def code_fingerprint(code):
    """Hash executable code without the supervisor's per-attempt file path.

    Normalize nested functions/comprehensions too. Keep bytecode, constants,
    names and line information so implementation changes remain distinct.
    Callers still bind captured inputs/dependencies through their work key.
    """
    def normalize(value):
        if isinstance(value, CodeType):
            return value.replace(co_filename='<parallel-work>',
                                 co_consts=tuple(normalize(c) for c in value.co_consts))
        return value
    return hashlib.sha256(marshal.dumps(normalize(code))).hexdigest()


@contextlib.contextmanager
def parallel(workers=1, stages=None, *, pending_bytes=64*2**20, inline_result_bytes=2**20):
    if workers < 1: raise ValueError('positive worker count required')
    selected = STAGES if stages is None else frozenset(stages)
    if selected - STAGES: raise ValueError('unknown parallel stages: '+str(selected-STAGES))
    if pending_bytes<1 or inline_result_bytes<1:raise ValueError('positive transport limits required')
    limits_token=_LIMITS.set((int(pending_bytes),int(inline_result_bytes)))
    token = _CONFIG.set((int(workers), selected))
    try: yield
    finally:
        _CONFIG.reset(token);_LIMITS.reset(limits_token)

def width(stage):
    count, stages = _CONFIG.get()
    return count if not _CHILD and stage in stages else 1

def route(path):
    """Return a private write path and read-only parent for each worker store."""
    override = _DATABASE.get()
    if override and str(Path(path).resolve()) == override[0]: path = override[1]
    if not _CHILD or not _ROUTING: return str(path), None
    original = str(Path(path).resolve())
    if original not in _SHARDS:
        root = Path(original).parent / 'parallel-shards' / _JOB
        root.mkdir(parents=True, exist_ok=True)
        key = hashlib.sha256(original.encode()).hexdigest()[:24]
        _SHARDS[original] = str(root / (key+'.sqlite'))
    return _SHARDS[original], original

def _execute(pair):
    global _CHILD, _JOB, _SHARDS
    index, job, item = pair
    _CHILD = True; _JOB = job; _SHARDS = {}
    try:
        value = _FUNCTION(item)
        if _TRANSPORT is not None:value=spill(value,*_TRANSPORT)
        return index, True, value, dict(_SHARDS)
    except Exception as error:
        return index, False, (type(error).__name__, str(error), traceback.format_exc()), dict(_SHARDS)

class ProcessMap:
    """Reusable process pool for a sequence of exact layer barriers."""
    def __init__(self, stage, function, key=None, max_workers=None, *, memory_budget_bytes=None, memory_estimate=None):
        self.stage, self.function, self.key = stage, function, key
        if (memory_budget_bytes is None)!=(memory_estimate is None):raise ValueError('memory budget requires an estimator')
        if memory_budget_bytes is not None and memory_budget_bytes<1:raise ValueError('positive memory budget required')
        self.memory_budget_bytes=memory_budget_bytes;self.memory_estimate=memory_estimate
        self.worker_count=min(width(stage),max_workers) if max_workers is not None else width(stage)
        self.transport_directory=None;self.previous_transport=None
        self.pending_byte_limit,self.inline_result_bytes=_LIMITS.get()
        self.peak_pending_bytes=0;self.peak_reserved_memory=0;self.spilled_results=0
        if max_workers is not None and max_workers < 1:
            raise ValueError('positive process limit required')
        self.max_workers = max_workers
        self.pool = None
        self.previous_function = None
    def __enter__(self):
        global _FUNCTION, _TRANSPORT
        count = width(self.stage)
        if self.max_workers is not None: count = min(count,self.max_workers)
        self.worker_count=count
        if count > 1:
            if 'fork' not in mp.get_all_start_methods():
                raise RuntimeError('Sage parallel backend requires fork-capable host')
            transport_root=os.environ.get('JONESREC_IPC_DIRECTORY')
            if transport_root:Path(transport_root).mkdir(parents=True,exist_ok=True)
            self.transport_directory=tempfile.TemporaryDirectory(prefix='jonesrec-ipc-',dir=transport_root)
            self.previous_transport=_TRANSPORT
            _TRANSPORT=(self.transport_directory.name,self.inline_result_bytes)
            self.previous_function = _FUNCTION
            _FUNCTION = self.function
            try:
                self.pool = futures.ProcessPoolExecutor(max_workers=count,mp_context=mp.get_context('fork'))
            except BaseException:
                _FUNCTION=self.previous_function;_TRANSPORT=self.previous_transport
                self.transport_directory.cleanup()
                raise
        return self
    def results(self, items, *, stage=None, key=None):
        """Stream completed batches; bounded pending submissions and no buffers
        of large result dictionaries beyond the caller's current reduction."""
        if self.pool is None:
            for index,item in enumerate(items):
                if self.memory_estimate is not None:
                    estimate=int(self.memory_estimate(item))
                    if estimate<0 or estimate>self.memory_budget_bytes:raise ValueError('item exceeds declared worker-memory budget')
                yield index,self.function(item)
            return
        active_stage=self.stage if stage is None else stage
        active_key=self.key if key is None else key
        if active_stage not in STAGES:raise ValueError('unknown parallel stage')
        from skein_store import digest, Store
        code = code_fingerprint(self.function.__code__)
        pending={};iterator=iter(enumerate(items));exhausted=False;failures=[]
        held=None;pending_bytes=0;reserved_memory=0
        while pending or not exhausted or held is not None:
            while not exhausted and len(pending)<2*self.worker_count:
                if held is None:
                    try:index,item=next(iterator)
                    except StopIteration:exhausted=True;break
                    encoded=pickle.dumps(item,protocol=4)
                    size=len(encoded)
                    estimate=int(self.memory_estimate(item)) if self.memory_estimate else 0
                    if estimate<0 or (self.memory_budget_bytes is not None and estimate>self.memory_budget_bytes):
                        raise ValueError('item exceeds declared worker-memory budget')
                    held=(index,item,size,estimate,hashlib.sha256(encoded).hexdigest())
                    del encoded
                index,item,size,estimate,identity=held
                if pending and (pending_bytes+size>self.pending_byte_limit or
                        (self.memory_budget_bytes is not None and reserved_memory+estimate>self.memory_budget_bytes)):
                    break
                # One oversized input runs alone: the input itself already
                # exists in the caller. This bound limits additional queuing.
                job=digest({'schema':'parallel-item-v2','stage':active_stage,'code':code,'key':active_key,
                            'index':index,'input':identity})
                pending[self.pool.submit(_execute,(index,job,item))]=(size,estimate)
                pending_bytes+=size;reserved_memory+=estimate;held=None
                self.peak_pending_bytes=max(self.peak_pending_bytes,pending_bytes)
                self.peak_reserved_memory=max(self.peak_reserved_memory,reserved_memory)
            if not pending:break
            ready,_=futures.wait(pending,return_when=futures.FIRST_COMPLETED)
            while ready:
                future=ready.pop()
                size,estimate=pending.pop(future)
                pending_bytes-=size;reserved_memory-=estimate
                try:index,ok,result,shards=future.result()
                except Exception as error:
                    failures.append(str(error));continue
                finally:
                    # A completed Future owns its result tuple. Drop it before
                    # yielding, and empty ready before submitting another batch.
                    del future
                try:
                    for original,shard in sorted(shards.items()): Store(original).merge(shard)
                    if not ok:
                        name,message,trace=result
                        failures.append('item '+str(index)+' '+name+': '+message+'\n'+trace)
                    else:
                        if isinstance(result,SpilledResult):
                            result=restore(result,self.transport_directory.name);self.spilled_results+=1
                        yield index,result
                finally:
                    del result,shards
        if failures:raise RuntimeError('parallel '+self.stage+' failed: '+'\n'.join(failures))
    def map(self,items, *, stage=None, key=None):
        items=list(items);output=[None]*len(items)
        for index,result in self.results(items,stage=stage,key=key):output[index]=result
        return output
    def __exit__(self, typ, value, trace):
        global _FUNCTION, _TRANSPORT
        if self.pool is not None:
            try:
                if typ is not None:
                    # Python 3.14 owns process termination/reaping. This is
                    # only explicit cancellation/error cleanup, never a guard.
                    if hasattr(self.pool,'terminate_workers'):
                        self.pool.terminate_workers()
                    else:
                        for process in list(self.pool._processes.values()):
                            if process.is_alive():process.terminate()
                        self.pool.shutdown(wait=True,cancel_futures=True)
                else:self.pool.shutdown(wait=True)
            finally:
                _FUNCTION = self.previous_function;_TRANSPORT=self.previous_transport
                if self.transport_directory is not None:self.transport_directory.cleanup()

def ordered_map(stage, function, items, key=None, *, pool=None):
    """Execute independently, import atomically, reduce in input order."""
    items = list(items)
    if pool is not None and width(stage)>1:
        if pool.function is not function:raise ValueError('warm pool dispatcher changed')
        return pool.map(items,stage=stage,key=key)
    if len(items) <= 1 or width(stage) <= 1: return [function(v) for v in items]
    with ProcessMap(stage,function,key,max_workers=len(items)) as mapper: return mapper.map(items)

@contextlib.contextmanager
def StoreRouting():
    """Internal: initialize an already resolved shard exactly once."""
    global _ROUTING
    previous = _ROUTING; _ROUTING = False
    try: yield
    finally: _ROUTING = previous

@contextlib.contextmanager
def database(path, default=None):
    """Explicitly redirect the legacy default DB, including imported constants.
    Other explicitly supplied stores keep their own identity and path.
    """
    if default is None:
        default=Path(__file__).resolve().parents[1]/'out/skein_longitude.sqlite'
    token=_DATABASE.set((str(Path(default).resolve()),str(Path(path).resolve())))
    try:yield
    finally:_DATABASE.reset(token)

def routing_identity():
    return os.getpid(), _JOB if _CHILD else None
