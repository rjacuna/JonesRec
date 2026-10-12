"""Durable external exit/signal receipts. No automatic timeout or state guard.

python3 twobridge/supervise_longitude.py --knot 5_2 --workers 2
Arguments after --command run a different child (used by lifecycle tests).
"""
import fcntl,json,os,signal,subprocess,sys,time
import hashlib
from pathlib import Path
from skein_store import Store,digest

ROOT=Path(__file__).resolve().parents[1]


def supervise(command,store_path,output_root):
    entry=ROOT/'twobridge/certify_knot.sage'
    source=entry.read_bytes() if str(entry) in command else None
    design={'schema':'longitude-supervisor-v1','command':command,'cwd':str(ROOT),
            'store':str(Path(store_path).resolve()),
            'entry_source_sha256':hashlib.sha256(source).hexdigest() if source else None}
    task=digest(design);directory=Path(output_root)/task;directory.mkdir(parents=True,exist_ok=True)
    with (directory/'lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        attempt=0
        while (directory/str(attempt)).exists():attempt+=1
        run=directory/str(attempt);run.mkdir();store=Store(store_path)
        child_command=list(command)
        if source is not None:
            snapshot=run/'certify_knot.sage';snapshot.write_bytes(source)
            child_command=[str(snapshot.resolve()) if v==str(entry) else v for v in command]
        store.put(task,'input',0,design);stopping=[];child=None
        def stop(signum,frame):
            stopping.append(signum)
            store.event(task,'user_stop_requested',attempt=attempt,signal=signum)
            if child is not None:
                try:os.killpg(child.pid,signal.SIGTERM)
                except ProcessLookupError:pass
        previous={s:signal.signal(s,stop) for s in (signal.SIGINT,signal.SIGTERM)}
        try:
            with (run/'worker.log').open('xb') as log:
                env=dict(os.environ,PYTHONPATH=str(ROOT/'twobridge'))
                child=subprocess.Popen(child_command,cwd=ROOT,env=env,stdin=subprocess.DEVNULL,
                                       stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
                launch={'attempt':attempt,'supervisor_pid':os.getpid(),'child_pid':child.pid,'log':str(run/'worker.log')}
                store.put(task,'launch',attempt,launch);print('LAUNCHED',json.dumps(launch),flush=True)
                if stopping:stop(stopping[-1],None)
                code=child.wait()
            # Read only this child's latest committed progress; a manifest
            # is completed only if the writer emitted kernel_checkpoint.
            store.event(task,'child_exit_observed',attempt=attempt,returncode=code,signal=-code if code<0 else None,user_stop=bool(stopping))
            from certification_progress import status
            run_ids=[];checkpoints={}
            for line in (run/'worker.log').open():
                if line.startswith('PROGRESS RUN '):run_ids.append(line.split()[2])
            for run_id in run_ids:
                for value in status(store.path,run_id):
                    if value.get('event')=='kernel_checkpoint':
                        key=value['work_task'];old=checkpoints.get(key)
                        if old is None or value['layer']>old['layer']:checkpoints[key]=value
            last=max(checkpoints.values(),key=lambda v:v['elapsed_seconds'],default=None)
            result={'attempt':attempt,'child_pid':child.pid,'returncode':code,
                    'signal':-code if code<0 else None,'user_stop':bool(stopping),
                    'last_completed_checkpoint':last,'completed_checkpoints':checkpoints,
                    'status':'user_stopped' if stopping else ('success' if code==0 else 'failed')}
            store.put(task,'exit',attempt,result)
            print('EXIT',json.dumps(result,sort_keys=True),flush=True)
            return code
        finally:
            for s,handler in previous.items():signal.signal(s,handler)


if __name__=='__main__':
    args=sys.argv[1:]
    if '--command' in args:
        i=args.index('--command');prefix=args[:i];command=args[i+1:]
        if not command:raise SystemExit('missing child command')
    else:prefix=args;command=['/usr/local/bin/sage','-python','-u',str(ROOT/'twobridge/certify_knot.sage'),*args]
    db=str(ROOT/'out/skein_longitude.sqlite')
    if '--db' in prefix:db=prefix[prefix.index('--db')+1]
    rc=supervise(command,db,ROOT/'out/longitude_launches')
    raise SystemExit(rc if rc>=0 else 128-rc)
