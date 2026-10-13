"""Low-overhead external pressure monitoring; no changes to the evaluator.

On macOS, sysctlbyname reads the OS pressure level directly without spawning
a command. Only an explicitly configured RSS backstop scans the process tree.
"""
import ctypes
from dataclasses import dataclass
import math
import os
from pathlib import Path
import signal
import subprocess
import sys
import time
from computation_resources import process_tree


@dataclass(frozen=True)
class WatchdogPolicy:
    system_pressure: bool = True
    rss_gib: float = None
    poll_seconds: float = 1.0
    recovery_seconds: float = 15.0
    terminate_seconds: float = 3.0
    max_restarts: int = 3
    stall_retries: int = 1
    available_percent: float = 10.0
    recovered_percent: float = 15.0

    def __post_init__(self):
        for name in ('poll_seconds','recovery_seconds','terminate_seconds'):
            value=getattr(self,name)
            if not math.isfinite(value) or value < 0 or (name=='poll_seconds' and value==0):
                raise ValueError(name+' must be finite and nonnegative (poll must be positive)')
        if self.rss_gib is not None and (not math.isfinite(self.rss_gib) or self.rss_gib<=0):
            raise ValueError('RSS limit must be finite and positive')
        if not self.system_pressure and self.rss_gib is None:
            raise ValueError('watchdog needs system pressure or an RSS limit')
        for name in ('max_restarts','stall_retries'):
            if type(getattr(self,name)) is not int or getattr(self,name)<0:
                raise ValueError(name+' must be a nonnegative integer')
        if self.stall_retries<1:raise ValueError('stall retries must be positive; use max restarts 0 to disable retry')
        if not 0<self.available_percent<self.recovered_percent<=100:
            raise ValueError('require 0 < low available % < recovered % <= 100')


class PressureSampler:
    def __init__(self,policy):
        self.policy=policy
        self.sysctl=None
        if policy.system_pressure and sys.platform=='darwin':
            self.sysctl=ctypes.CDLL(None,use_errno=True).sysctlbyname
            self.sysctl.argtypes=[ctypes.c_char_p,ctypes.c_void_p,ctypes.POINTER(ctypes.c_size_t),
                                 ctypes.c_void_p,ctypes.c_size_t]
            self.sysctl.restype=ctypes.c_int

    def __call__(self,root=None):
        result={'pressured':False,'recovered':True,'reasons':[]}
        if self.policy.system_pressure:
            if sys.platform=='darwin':
                level=ctypes.c_uint32();size=ctypes.c_size_t(ctypes.sizeof(level))
                if self.sysctl(b'kern.memorystatus_vm_pressure_level',ctypes.byref(level),
                               ctypes.byref(size),None,0):
                    raise OSError(ctypes.get_errno(),'cannot read macOS memory pressure')
                # XNU exports dispatch pressure flags: normal=1, warning=2,
                # critical=4 (kern_memorystatus_notify.c sysctl handler).
                if level.value not in (1,2,4):raise ValueError('unknown macOS pressure level')
                result['macos_pressure']={1:'normal',2:'warning',4:'critical'}[level.value]
                result['recovered']=level.value==1
                if level.value!=1:result['reasons'].append('system_memory_pressure')
            elif sys.platform.startswith('linux'):
                values={line.split(':')[0]:int(line.split()[1]) for line in
                        Path('/proc/meminfo').read_text().splitlines() if ':' in line}
                available=100*values['MemAvailable']/values['MemTotal']
                result['available_percent']=available
                result['recovered']=available>=self.policy.recovered_percent
                if available<=self.policy.available_percent:result['reasons'].append('low_available_memory')
            else:
                raise RuntimeError('system-pressure watchdog supports macOS and Linux')
        if root is not None and self.policy.rss_gib is not None:
            rss=sum(process_tree(root).values());result['job_rss_bytes']=rss
            if rss>self.policy.rss_gib*2**30:result['reasons'].append('job_rss_limit')
        result['pressured']=bool(result['reasons'])
        return result


def signal_group(child,signum):
    """Child was launched in its own session; never signal other user jobs."""
    try:os.killpg(child.pid,signum)
    except ProcessLookupError:pass


def terminate_group(child,grace):
    signal_group(child,signal.SIGTERM)
    try:child.wait(timeout=grace)
    except subprocess.TimeoutExpired:pass
    # A coordinator may exit before a worker that ignores SIGTERM. Kill the
    # surviving group even if the coordinator has already exited.
    signal_group(child,signal.SIGKILL)
    return child.wait()


def wait_recovery(sample,policy,stopping,event,*,initial=False):
    healthy_since=None;announced=False
    while not stopping():
        observation=sample(None);now=time.monotonic()
        if observation['recovered']:
            if initial:return True
            if healthy_since is None:healthy_since=now
            if now-healthy_since>=policy.recovery_seconds:return True
        else:
            initial=False;healthy_since=None
        if not announced:
            event('watchdog_waiting_for_recovery',observation=observation)
            announced=True
        time.sleep(min(policy.poll_seconds,0.5))
    return False


def monitor(child,sample,policy,stopping):
    """Return child exit code and only *our* reason for stopping it."""
    while child.poll() is None:
        if stopping():
            return terminate_group(child,policy.terminate_seconds),None
        try:observation=sample(child.pid)
        except Exception as error:
            return terminate_group(child,policy.terminate_seconds),{'monitor_error':str(error)}
        if observation['pressured'] and child.poll() is None:
            return terminate_group(child,policy.terminate_seconds),observation
        try:child.wait(timeout=policy.poll_seconds)
        except subprocess.TimeoutExpired:pass
    # Cleanup orphaned group members after an unexpected coordinator exit.
    signal_group(child,signal.SIGKILL)
    return child.returncode,None


class RestartBudget:
    """Retry only memory stops; never loop indefinitely at the same frontier."""
    def __init__(self,policy):
        self.policy=policy;self.restarts=0;self.last=None;self.stalls=0

    def decision(self,progress):
        if self.last is not None and progress==self.last:self.stalls+=1
        else:self.stalls=0
        self.last=dict(progress)
        if self.stalls>=self.policy.stall_retries:
            return 'memory_stalled'
        if self.restarts>=self.policy.max_restarts:
            return 'memory_restart_limit'
        self.restarts+=1
        return 'memory_restart'


def add_watchdog_arguments(parser):
    from argparse import BooleanOptionalAction
    parser.add_argument('--watchdog',action=BooleanOptionalAction,default=True)
    parser.add_argument('--watchdog-system-pressure',action=BooleanOptionalAction,default=True)
    parser.add_argument('--watchdog-rss-gib',type=float)
    parser.add_argument('--watchdog-poll-seconds',type=float,default=1)
    parser.add_argument('--watchdog-recovery-seconds',type=float,default=15)
    parser.add_argument('--watchdog-terminate-seconds',type=float,default=3)
    parser.add_argument('--watchdog-max-restarts',type=int,default=3)
    parser.add_argument('--watchdog-stall-retries',type=int,default=1)
    parser.add_argument('--watchdog-available-percent',type=float,default=10)
    parser.add_argument('--watchdog-recovered-percent',type=float,default=15)


def policy_from_args(args):
    if not args.watchdog:return None
    return WatchdogPolicy(**{name:getattr(args,'watchdog_'+name) for name in WatchdogPolicy.__dataclass_fields__})
