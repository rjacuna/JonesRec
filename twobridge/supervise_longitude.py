"""External memory-pressure watchdog with checkpoint-based automatic resume.

python3 twobridge/supervise_longitude.py --knot 4_1 --workers 1
The CLI enables the watchdog; --no-watchdog retains one-shot supervision.
Arguments after --command select another checkpoint-aware child command.
"""
import argparse
from contextlib import closing
from dataclasses import asdict
import fcntl
import hashlib
import json
import os
from pathlib import Path
import signal
import sqlite3
import subprocess
import sys
from skein_store import Store,digest
from external_memory_watchdog import (PressureSampler,RestartBudget,add_watchdog_arguments,
    policy_from_args,wait_recovery,monitor,signal_group,terminate_group)

ROOT=Path(__file__).resolve().parents[1]


def source_identity():
    """Refuse to auto-resume under changed producer code or task identities."""
    files=[p for directory in ('twobridge','skein','aj') for p in (ROOT/directory).rglob('*.py')
           if '.ipynb_checkpoints' not in p.parts]
    files.append(ROOT/'twobridge/certify_knot.sage')
    return digest({str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
                   for p in sorted(files)})


def completed_progress(store,log):
    # No checkpoint polling during computation. After exit, inspect this
    # attempt's committed events, including still-unmerged worker shards.
    from certification_progress import status
    run_ids=[];checkpoints={};progress={};addresses=set()
    with Path(log).open() as stream:
        for line in stream:
            if line.startswith('PROGRESS RUN '):run_ids.append(line.split()[2])
    for run_id in run_ids:
        for value in status(store.path,run_id):
            event=value.get('event');task=value.get('work_task')
            if task is None:continue
            addresses.add((value['origin_store'],task));addresses.add((store.path,task))
            if event=='kernel_checkpoint':
                old=checkpoints.get(task)
                if old is None or value['layer']>old['layer']:checkpoints[task]=value
                progress['kernel:'+task]=max(progress.get('kernel:'+task,0),value['layer'])
            elif event=='kernel_completed':
                progress['kernel:'+task]=max(progress.get('kernel:'+task,0),value['layers']+1)
            elif event=='result_saved':
                progress['result:'+task]=1
    # A process can die between committing a manifest/result and emitting its
    # progress event. Read binding metadata only; never load giant coefficients.
    for path,task in addresses:
        with closing(sqlite3.connect(Path(path).resolve().as_uri()+'?mode=ro',uri=True)) as db:
            for kind,slot in db.execute("SELECT kind,slot FROM skein_bindings WHERE task=? AND kind IN "
                    "('laurent_frontier','laurent_disk_frontier','result')",(task,)):
                if kind=='result':progress['result:'+task]=1
                else:progress['kernel:'+task]=max(progress.get('kernel:'+task,0),int(slot))
    return checkpoints,progress


def supervise(command,store_path,output_root,policy=None,*,sample=None):
    entry=ROOT/'twobridge/certify_knot.sage'
    source=entry.read_bytes() if str(entry) in command else None
    sources=source_identity() if policy is not None else None
    design={'schema':'longitude-supervisor-v2','command':command,'cwd':str(ROOT),
            'store':str(Path(store_path).resolve()),
            'entry_source_sha256':hashlib.sha256(source).hexdigest() if source else None,
            'producer_sources':sources}
    # Policies describe attempts, not mathematical work or worker shard paths.
    task=digest(design);directory=Path(output_root)/task;directory.mkdir(parents=True,exist_ok=True)
    with (directory/'lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        store=Store(store_path);store.put(task,'input',0,design)
        stopping=[];child=None;attempt=0;progress={}
        budget=RestartBudget(policy) if policy is not None else None
        sample=sample or (PressureSampler(policy) if policy is not None else None)
        def event(kind,**details):
            store.event(task,kind,attempt=attempt,**details)
            print('WATCHDOG '+json.dumps(dict(event=kind,attempt=attempt,**details),sort_keys=True),flush=True)
        def stop(signum,frame):
            stopping.append(signum)
            # Keep the signal handler free of SQLite writes and allocations of
            # new checkpoints. The loop records the explicit user stop.
            if child is not None:signal_group(child,signal.SIGTERM)
        previous={s:signal.signal(s,stop) for s in (signal.SIGINT,signal.SIGTERM)}
        try:
            first=True
            while True:
                while (directory/str(attempt)).exists():attempt+=1
                if policy is not None:
                    try:
                        ready=wait_recovery(sample,policy,lambda:bool(stopping),event,initial=first)
                    except Exception as error:
                        event('memory_monitor_failed',error=str(error));return 86
                    if not ready:
                        event('user_stopped_while_waiting',signal=stopping[-1]);return 128+stopping[-1]
                    if source_identity()!=sources:
                        event('source_changed_auto_resume_refused');return 86
                if stopping:return 128+stopping[-1]
                run=directory/str(attempt);run.mkdir();child_command=list(command)
                if source is not None:
                    snapshot=run/'certify_knot.sage';snapshot.write_bytes(source)
                    child_command=[str(snapshot.resolve()) if v==str(entry) else v for v in command]
                if policy is not None:
                    store.put(task,'watchdog_policy',attempt,asdict(policy))
                with (run/'worker.log').open('xb') as log:
                    env=dict(os.environ,PYTHONPATH=str(ROOT/'twobridge'))
                    child=subprocess.Popen(child_command,cwd=ROOT,env=env,stdin=subprocess.DEVNULL,
                                           stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
                    launch={'attempt':attempt,'supervisor_pid':os.getpid(),'child_pid':child.pid,'log':str(run/'worker.log')}
                    store.put(task,'launch',attempt,launch);print('LAUNCHED',json.dumps(launch),flush=True)
                    if policy is not None:
                        code,pressure=monitor(child,sample,policy,lambda:bool(stopping))
                    else:
                        pressure=None
                        while child.poll() is None:
                            if stopping:
                                terminate_group(child,3);break
                            try:child.wait(timeout=0.25)
                            except subprocess.TimeoutExpired:pass
                        code=child.returncode
                        signal_group(child,signal.SIGKILL)
                checkpoints,new_progress=completed_progress(store,run/'worker.log')
                for key,value in new_progress.items():progress[key]=max(progress.get(key,0),value)
                last=max(checkpoints.values(),key=lambda v:v['elapsed_seconds'],default=None)
                if stopping:state='user_stopped'
                elif pressure and 'monitor_error' in pressure:state='memory_monitor_failed'
                elif pressure:state=budget.decision(progress)
                else:state='success' if code==0 else 'failed'
                result={'attempt':attempt,'child_pid':child.pid,'returncode':code,
                        'signal':-code if code<0 else None,'user_stop':bool(stopping),
                        'last_completed_checkpoint':last,'completed_checkpoints':checkpoints,
                        'durable_progress':progress.copy(),'memory_observation':pressure,'status':state}
                store.put(task,'exit',attempt,result);print('EXIT',json.dumps(result,sort_keys=True),flush=True)
                child=None
                if state!='memory_restart':
                    if state.startswith('memory_'):return 86
                    return (128+stopping[-1]) if stopping else code
                event('automatic_resume_scheduled',restart=budget.restarts)
                first=False;attempt+=1
        finally:
            if child is not None:
                terminate_group(child,policy.terminate_seconds if policy else 3)
            for s,handler in previous.items():signal.signal(s,handler)


def main(argv=None):
    argv=list(sys.argv[1:] if argv is None else argv)
    parser=argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    add_watchdog_arguments(parser)
    parser.add_argument('--output-root',default=str(ROOT/'out/longitude_launches'))
    if '--command' in argv:
        i=argv.index('--command');prefix=argv[:i];command=argv[i+1:]
        if not command:parser.error('missing child command')
    else:prefix=argv;command=None
    options,child_args=parser.parse_known_args(prefix)
    db=str(ROOT/'out/skein_longitude.sqlite')
    # Use the same DB for lifecycle receipts and the child, including --db=PATH.
    for i,value in enumerate(child_args):
        if value=='--db':
            if i+1==len(child_args):parser.error('missing --db value')
            db=child_args[i+1]
        elif value.startswith('--db='):db=value.split('=',1)[1]
    if command is None:
        command=['/usr/local/bin/sage','-python','-u',str(ROOT/'twobridge/certify_knot.sage'),*child_args]
    else:
        # Prefix flags of custom commands belong to this supervisor, not the child.
        allowed=argparse.ArgumentParser(add_help=False);allowed.add_argument('--db')
        allowed.parse_args(child_args)
    try:policy=policy_from_args(options)
    except ValueError as error:parser.error(str(error))
    rc=supervise(command,db,options.output_root,policy)
    return rc if rc>=0 else 128-rc


if __name__=='__main__':raise SystemExit(main())
