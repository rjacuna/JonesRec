"""Default U/V admission policy, independent of knot and arithmetic kernel."""
from dataclasses import dataclass,replace
import os
from pathlib import Path


def available_cores():
    count=len(os.sched_getaffinity(0)) if hasattr(os,'sched_getaffinity') else (os.cpu_count() or 1)
    try:
        quota,period=Path('/sys/fs/cgroup/cpu.max').read_text().split()
        if quota!='max':count=min(count,max(1,int(quota)//int(period)))
    except (OSError,ValueError):pass
    return max(1,count)


@dataclass(frozen=True)
class ColumnAdmission:
    """Initial full-core admission; pressure restarts require a new completion.

    Memory headroom is checked separately. Repeated checkpoint progress is not
    a completion, and repeated completion notices do not unlock another worker.
    """
    completed: frozenset=frozenset()
    blocked: tuple=()

    def initial(self,jobs,cores=None):
        limit=available_cores() if cores is None else cores
        if limit<1:raise ValueError('positive core count required')
        return tuple(jobs)[:limit]

    def pressure_stopped(self,label):
        blocked=dict(self.blocked);blocked[label]=len(self.completed)
        return replace(self,blocked=tuple(sorted(blocked.items())))

    def column_completed(self,label):
        return replace(self,completed=self.completed|{label})

    def may_start(self,label):
        generation=dict(self.blocked).get(label)
        return generation is None or len(self.completed)>generation

    def as_dict(self):
        return {'completed':sorted(self.completed),'blocked':dict(self.blocked)}

    @classmethod
    def from_dict(cls,value):
        return cls(frozenset(value.get('completed',())),tuple(sorted(value.get('blocked',{}).items())))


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
