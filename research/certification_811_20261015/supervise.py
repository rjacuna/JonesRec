"""Run the recoverable attempt with the existing external pressure monitor."""
import json,os,signal,subprocess,sys,time,shutil
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'twobridge'))
from external_memory_watchdog import PressureSampler,WatchdogPolicy,terminate_group

def main():
    policy=WatchdogPolicy(rss_gib=18,max_restarts=0)
    sample=PressureSampler(policy)
    child=subprocess.Popen([sys.executable,str(HERE/'run.py'),*sys.argv[1:]],cwd=ROOT,start_new_session=True)
    def stop(signum,frame):
        terminate_group(child,policy.terminate_seconds);raise SystemExit(128+signum)
    signal.signal(signal.SIGTERM,stop);signal.signal(signal.SIGINT,stop)
    with (HERE/'supervisor.jsonl').open('a',buffering=1) as log:
        log.write(json.dumps({'event':'started','pid':child.pid,'time':time.time(),'rss_limit_gib':18})+'\n')
        while child.poll() is None:
            observation=sample(child.pid)
            if observation['pressured'] or shutil.disk_usage(ROOT).free<4*1024**3:
                log.write(json.dumps({'event':'resource_stop','observation':observation,
                                     'free_disk_bytes':shutil.disk_usage(ROOT).free,'time':time.time()})+'\n')
                terminate_group(child,policy.terminate_seconds)
                raise SystemExit(75)
            time.sleep(1)
        log.write(json.dumps({'event':'exited','returncode':child.returncode,'time':time.time()})+'\n')
    raise SystemExit(child.returncode)

if __name__=='__main__':main()
