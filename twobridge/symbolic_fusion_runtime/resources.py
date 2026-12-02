"""Current memory pressure, portable peak reporting, and complete source pins."""
import ast,hashlib,os,platform,resource,sys,time
from pathlib import Path
import psutil

def peak_bytes(raw=None,system=None):
    raw=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss if raw is None else raw
    return int(raw)*(1 if (system or sys.platform)=='darwin' else 1024)
_process=psutil.Process()
_children=[]
_children_refreshed=0.0

def cgroup_headroom(limit,current,inactive_file=0):
    # Clean inactive file cache is reclaimable; count it as usable capacity,
    # rather than mistaking peer-shuffle cache for unreclaimable actor heaps.
    return min(limit,max(0,limit-current+max(0,inactive_file)))

def memory_snapshot():
    global _children,_children_refreshed
    proc=_process;rss=proc.memory_info().rss
    # Enumerating the system process table at every algebra event is expensive
    # on macOS. Host/cgroup availability remains fresh; child membership is
    # refreshed twice a second, with live RSS read on every sample.
    now=time.monotonic()
    if now-_children_refreshed>=.5:
        _children=proc.children(recursive=True);_children_refreshed=now
    for child in _children:
        try:rss+=child.memory_info().rss
        except psutil.Error:pass
    available=psutil.virtual_memory().available;limit=None;current=None;reclaimable=0
    try:
        root=Path('/sys/fs/cgroup');value=(root/'memory.max').read_text().strip()
        if value!='max':
            limit=int(value);current=int((root/'memory.current').read_text())
            try:reclaimable=int(dict(line.split() for line in (root/'memory.stat').read_text().splitlines()).get('inactive_file','0'))
            except (OSError,ValueError):pass
            available=min(available,cgroup_headroom(limit,current,reclaimable))
    except (OSError,ValueError):pass
    return dict(process_tree_rss_bytes=rss,peak_rss_bytes=peak_bytes(),available_bytes=available,host_total_bytes=psutil.virtual_memory().total,cgroup_limit_bytes=limit,cgroup_current_bytes=current,cgroup_reclaimable_bytes=reclaimable)
def pressure(snapshot,reserve=2*2**30,ceiling=None):
    # Reserve covers next-step/serialization growth; not a guarantee against a
    # single arbitrarily large algebra allocation.
    return snapshot['available_bytes']<reserve or (ceiling is not None and snapshot['process_tree_rss_bytes']>=ceiling)
def source_pin(entry,roots,inputs):
    roots=[Path(p).resolve() for p in roots];seen={};pending=[Path(entry).resolve()]
    # Include all runtime modules so optional kernels and codecs are pinned too.
    pending+=list(Path(entry).resolve().parent.glob('*.py'))
    while pending:
        path=pending.pop()
        if str(path) in seen:continue
        raw=path.read_bytes();seen[str(path)]=hashlib.sha256(raw).hexdigest()
        for node in ast.walk(ast.parse(raw)):
            modules=([a.name for a in node.names] if isinstance(node,ast.Import) else [node.module] if isinstance(node,ast.ImportFrom) and node.module else [])
            for mod in modules:
                for root in roots:
                    candidate=root/(mod.replace('.','/')+'.py')
                    if candidate.is_file():pending.append(candidate.resolve());break
    import sage.env
    return {'schema':'fusion-runtime-v2','sources':seen,'inputs':{str(Path(p).resolve()):hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in inputs},'runtime':{'python':sys.version,'sage':sage.env.SAGE_VERSION,'platform':platform.system(),'machine':platform.machine()}}


def memory_thresholds(worker_count, memory_limit=232*2**30):
    """Soft stop and emergency thresholds inside the container's hard limit.

    A sole worker is not evicted at the concurrency threshold. Leave reserve
    for the coordinator/serialization; the hard cgroup limit protects the host.
    These thresholds reduce OOM risk, not bound arbitrary single allocations.
    """
    if worker_count<1 or memory_limit<=0:raise ValueError('positive workers and memory limit required')
    reserve=min(8*2**30,memory_limit//8)
    if worker_count==1:return memory_limit-reserve,memory_limit-reserve//2
    # Preserve the calibrated 232 GiB profile while scaling larger/smaller
    # containers proportionally. Do not cap 768 GiB machines at 190 GiB.
    return memory_limit*190//232, min(memory_limit*214//232,memory_limit-reserve)
