"""Optional process-tree RSS guard and disk-frontier settings (stdlib only).

RSS is sampled, not an OS allocation limit. Leave room for the OS, other apps,
shared-page double counting, and allocations between samples.
"""
import argparse
import contextlib
import contextvars
from dataclasses import dataclass
import json
import math
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time


class MemoryBudgetExceeded(RuntimeError):
    pass


@dataclass(frozen=True)
class Resources:
    frontier_storage: str = 'memory'
    frontier_chunk_terms: int = 4096
    frontier_cache_mib: int = 32
    frontier_directory: str = None
    memory_limit_gib: float = None
    memory_poll_seconds: float = 0.25

    def __post_init__(self):
        if self.frontier_storage not in ('memory', 'disk'):
            raise ValueError('frontier storage must be memory or disk')
        for name in ('frontier_chunk_terms', 'frontier_cache_mib'):
            value = getattr(self, name)
            if isinstance(value, bool) or not isinstance(value, int) or value < 1:
                raise ValueError(name+' must be a positive integer')
        for name in ('memory_limit_gib', 'memory_poll_seconds'):
            value = getattr(self, name)
            if (name == 'memory_poll_seconds' and value is None) or (value is not None and
                    (not math.isfinite(value) or value <= 0)):
                raise ValueError(name+' must be finite and positive')


_RESOURCES = contextvars.ContextVar('computation_resources', default=Resources())


def current_resources():
    return _RESOURCES.get()


def process_tree(root, exclude=()):
    """Current RSS bytes for root and descendants; never use lifetime maxrss."""
    rows = subprocess.check_output(['ps', '-axo', 'pid=,ppid=,rss='], text=True)
    records = {}
    for row in rows.splitlines():
        pid, parent, kib = map(int, row.split())
        records[pid] = (parent, kib*1024)
    children = {}
    for pid, (parent, _) in records.items():
        children.setdefault(parent, []).append(pid)
    pending = [root]; result = {}
    while pending:
        pid = pending.pop()
        if pid in exclude or pid not in records:
            continue
        result[pid] = records[pid][1]
        pending.extend(children.get(pid, ()))
    return result


def _watch(root, limit, interval, receipt):
    # This independent interpreter can interrupt native Sage work as well as
    # Python loops. It only signals the monitored computation and descendants.
    while os.getppid() == root:
        try:
            tree = process_tree(root, exclude=(os.getpid(),))
            if not tree:
                return
            rss = sum(tree.values())
            if rss <= limit:
                time.sleep(interval)
                continue
            reason = {'reason': 'memory_limit', 'rss_bytes': rss, 'limit_bytes': limit}
        except Exception as error:
            tree = {root: 0}
            reason = {'reason': 'memory_monitor_failed', 'error': str(error)}
        Path(receipt).write_text(json.dumps(reason))
        print('MEMORY GUARD '+json.dumps(reason), file=sys.stderr, flush=True)
        try:
            os.kill(root, signal.SIGINT)
        except ProcessLookupError:
            return
        # Allow Python to roll back the active chunk and close worker pools.
        # If native code does not yield, enforce termination after a short grace.
        time.sleep(3)
        if os.getppid() != root:
            return
        try:
            tree = process_tree(root, exclude=(os.getpid(),))
        except Exception:
            tree = {root: 0}
        for pid in [p for p in tree if p != root]+[root]:
            try:
                os.kill(pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        return


@contextlib.contextmanager
def resources(options=None, **kwargs):
    """Settings are inherited by fork workers; one guard covers the entire job."""
    options = options if options is not None else Resources(**kwargs)
    token = _RESOURCES.set(options)
    watcher = None
    try:
        with tempfile.TemporaryDirectory(prefix='jonesrec-memory-') as directory:
            receipt = Path(directory)/'guard.json'
            if options.memory_limit_gib is not None:
                # Fail before starting work if process accounting is unavailable.
                tree = process_tree(os.getpid())
                limit = int(options.memory_limit_gib*2**30)
                if sum(tree.values()) > limit:
                    raise MemoryBudgetExceeded('process tree already exceeds memory limit')
                watcher = subprocess.Popen([sys.executable, str(Path(__file__).resolve()),
                    '--watch', str(os.getpid()), str(limit), str(options.memory_poll_seconds), str(receipt)])
            try:
                yield options
            finally:
                if watcher is not None:
                    watcher.terminate()
                    watcher.wait(timeout=5)
                if receipt.exists():
                    raise MemoryBudgetExceeded('computation stopped: '+receipt.read_text())
    finally:
        _RESOURCES.reset(token)


def add_resource_arguments(parser):
    parser.add_argument('--frontier-storage', choices=('memory', 'disk'), default='memory',
                        help='disk streams Laurent frontier terms through durable SQLite batches')
    parser.add_argument('--frontier-chunk-terms', type=int, default=4096,
                        help='maximum input terms per disk transaction (splits large polynomials)')
    parser.add_argument('--frontier-cache-mib', type=int, default=32,
                        help='SQLite page cache per disk frontier; temporary sorts use disk')
    parser.add_argument('--frontier-directory', help='disk workspace directory; defaults beside the facts DB')
    parser.add_argument('--memory-limit-gib', type=float,
                        help='sampled RSS limit for this computation and all its worker processes')
    parser.add_argument('--memory-poll-seconds', type=float, default=0.25)


def resources_from_args(args):
    return Resources(**{name: getattr(args, name) for name in Resources.__dataclass_fields__})


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--watch', nargs=4, required=True)
    root, limit, interval, receipt = parser.parse_args().watch
    _watch(int(root), int(limit), float(interval), receipt)
