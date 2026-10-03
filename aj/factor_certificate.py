"""Kernel checking for supplied-factor reduction proofs.

This is not the generic annihilator certifier. That route must obtain a
quantitative budget from the sequence presentation and use its finite cutoff.
The former supplied-residual-recurrence candidate exporter was removed.
"""
from pathlib import Path
import os
import shlex
import subprocess
import sys
import tempfile


def _guarded_ancestor():
    """An enclosing watchdog already accounts for all of our descendants.

    Starting another lock holder from its child would deadlock the shared
    lane. Inspect the live parent chain rather than accepting an environment
    flag claiming that the computation is guarded.
    """
    snapshot=subprocess.check_output(['ps','-axo','pid=,ppid=,command='],text=True)
    parents={}
    for line in snapshot.splitlines():
        fields=line.strip().split(None,2)
        if len(fields)==3:parents[int(fields[0])]=(int(fields[1]),fields[2])
    pid=os.getpid();seen=set()
    while pid in parents and pid not in seen:
        seen.add(pid);pid,command=parents[pid]
        if pid not in parents:break
        try:args=shlex.split(parents[pid][1])
        except ValueError:continue
        # All repository watchdog invocations use this script. The guard's
        # runner stays alive until its whole monitored child family finishes.
        if any(Path(arg).name=='memory_guard.py' and Path(arg).parent.name=='aj'
               for arg in args[:3]) and '_guardian' not in args:
            return True
    return False


def check_and_publish(source, destination=None):
    """Publish only after Lean accepts the generated kernel proof."""
    root=Path(__file__).resolve().parents[1]
    with tempfile.TemporaryDirectory(prefix='jr-discovery-cert-') as tmp:
        path=Path(tmp)/'Reduction.lean';path.write_text(source)
        command=['lake','env','lean',str(path)]
        if not _guarded_ancestor():
            command=[sys.executable,str(root/'aj/memory_guard.py'),
                     '--cwd',str(root/'lean'),'--']+command
        proc=subprocess.run(command,cwd=root/'lean',
                            capture_output=True,text=True)
        log=proc.stdout+proc.stderr
        if proc.returncode or 'sorryAx' in log:
            raise RuntimeError('Lean rejected generated reduction proof:\n'+log)
    if destination is not None:
        destination=Path(destination)
        destination.parent.mkdir(parents=True,exist_ok=True)
        destination.write_text(source)
