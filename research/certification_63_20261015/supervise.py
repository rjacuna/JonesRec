"""Run the recoverable attempt with the existing external pressure monitor."""
import json,signal,subprocess,sys,time,shutil
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'twobridge'))
from external_memory_watchdog import PressureSampler,WatchdogPolicy,terminate_group

def must_stop(observation,free_disk_bytes):
    """Allow macOS warning pressure; retain critical-pressure and disk stops."""
    return observation.get('macos_pressure')=='critical' or free_disk_bytes<4*1024**3


def main():
    policy=WatchdogPolicy(rss_gib=None,max_restarts=0)
    sample=PressureSampler(policy)
    child=subprocess.Popen([sys.executable,str(ROOT/'twobridge/enhanced_certification.py'),'--knot','6_3','--directory',str(ROOT/'out/certification_63_20261015'),*sys.argv[1:]],cwd=ROOT,start_new_session=True)
    def stop(signum,frame):
        terminate_group(child,policy.terminate_seconds);raise SystemExit(128+signum)
    signal.signal(signal.SIGTERM,stop);signal.signal(signal.SIGINT,stop)
    with (HERE/'supervisor.jsonl').open('a',buffering=1) as log:
        log.write(json.dumps({'event':'started','pid':child.pid,'time':time.time(),'rss_limit_gib':None,'stop_pressure':'critical'})+'\n')
        last_pressure=None
        while child.poll() is None:
            try:
                observation=sample(child.pid)
                free_disk_bytes=shutil.disk_usage(ROOT).free
            except Exception:
                terminate_group(child,policy.terminate_seconds)
                raise
            pressure=observation.get('macos_pressure')
            if pressure!=last_pressure:
                log.write(json.dumps({'event':'pressure_changed','observation':observation,'time':time.time()})+'\n')
                last_pressure=pressure
            if must_stop(observation,free_disk_bytes):
                log.write(json.dumps({'event':'resource_stop','observation':observation,
                                     'free_disk_bytes':free_disk_bytes,'time':time.time()})+'\n')
                terminate_group(child,policy.terminate_seconds)
                raise SystemExit(75)
            time.sleep(1)
        log.write(json.dumps({'event':'exited','returncode':child.returncode,'time':time.time()})+'\n')
    raise SystemExit(child.returncode)

if __name__=='__main__':main()
