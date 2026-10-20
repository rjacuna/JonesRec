"""Local supervised attempt; never starts AWS or retries a pressure pause."""
import json,os,signal,subprocess,sys,time,shutil,hashlib
from pathlib import Path
import psutil
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1];GIB=2**30
stop=False

def request_stop(*args):
 global stop
 stop=True
signal.signal(signal.SIGTERM,request_stop);signal.signal(signal.SIGINT,request_stop)

def atomic(path,value):
 tmp=path.with_suffix(path.suffix+'.tmp')
 with tmp.open('w') as f:json.dump(value,f,sort_keys=True);f.flush();os.fsync(f.fileno())
 os.replace(tmp,path)

def stage(name,command):
 global stop
 with (HERE/(name+'.log')).open('ab') as log:
  child=subprocess.Popen(command,cwd=ROOT,stdout=log,stderr=subprocess.STDOUT,start_new_session=True,
                         env={**os.environ,'OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1'})
  requested=False;reason=None;strikes=0
  while child.poll() is None:
   try:
    proc=psutil.Process(child.pid);tree=[proc]+proc.children(recursive=True)
    rss=sum(p.memory_info().rss for p in tree if p.is_running())
   except psutil.Error:rss=0
   available=psutil.virtual_memory().available;free=shutil.disk_usage(HERE).free
   pressure=available<4*GIB or rss>16*GIB or free<8*GIB
   strikes=strikes+1 if pressure else 0
   if (stop or strikes>=3) and not requested:
    reason='user_stop' if stop else 'memory_or_disk_headroom';child.send_signal(signal.SIGTERM);requested=True
   hard=available<GIB or rss>20*GIB or free<2*GIB
   if hard:
    reason='emergency_resource_stop';os.killpg(child.pid,signal.SIGKILL);requested=True
   atomic(HERE/'status.json',{'phase':name,'pid':child.pid,'driver_pid':os.getpid(),'time':time.time(),
      'rss_bytes':rss,'available_bytes':available,'swap_used_bytes':psutil.swap_memory().used,
      'disk_free_bytes':free,'stop_requested':requested,'reason':reason,'AWS_used':False})
   time.sleep(2)
  code=child.wait()
  atomic(HERE/'status.json',{'phase':name,'returncode':code,'time':time.time(),'stop_requested':requested,
      'reason':reason,'state':'complete' if code==0 else 'paused' if code==75 or requested else 'failed','AWS_used':False})
  if code:raise SystemExit(code if code>0 else 75)

if __name__=='__main__':
 command=[sys.executable,str(ROOT/'twobridge/symbolic_fusion_runtime/optimized.py'),
          '--design',str(HERE/'design.json'),'--out',str(HERE/'fusion'),
          '--workers','2','--reserve-gib','4','--memory-gib','16','--checkpoint-seconds','480','--half-first']
 stage('fusion',command)
 if stop:raise SystemExit(75)
 stage('certification',[sys.executable,str(HERE/'certify.py')])
