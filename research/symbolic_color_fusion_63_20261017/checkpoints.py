"""Content-addressed latest-only checkpoints; verify before replacing the head."""
import gzip,hashlib,json,os,time,signal
from pathlib import Path
STOP=False;REQUEST=False

def signal_handler(sig,frame):
 global STOP,REQUEST
 REQUEST=True
 if sig in (signal.SIGTERM,signal.SIGINT):STOP=True
for sig in (signal.SIGTERM,signal.SIGINT,signal.SIGUSR1):signal.signal(sig,signal_handler)

def canonical(value):return json.dumps(value,sort_keys=True,separators=(',',':')).encode()
def atomic(path,data):
 tmp=path.with_name(path.name+'.tmp-'+str(os.getpid()))
 with tmp.open('xb') as f:f.write(data);f.flush();os.fsync(f.fileno())
 os.replace(tmp,path)
 fd=os.open(path.parent,os.O_RDONLY)
 try:os.fsync(fd)
 finally:os.close(fd)
class Store:
 def __init__(self,path,pin):
  self.path=Path(path);self.path.mkdir(exist_ok=True);self.pin=pin;self.last={};self.resumed=[]
  identity=self.path/'identity.json'
  if identity.exists():assert json.loads(identity.read_text())==pin,'checkpoint sources/inputs changed'
  else:atomic(identity,canonical(pin))
 def load(self,key):
  p=self.path/(key+'.head.json')
  if not p.exists():return None
  h=json.loads(p.read_text());raw=gzip.decompress((self.path/h['file']).read_bytes());assert hashlib.sha256(raw).hexdigest()==h['sha256']
  self.resumed.append(key);return json.loads(raw)
 def save(self,key,obj):
  raw=canonical(obj);sha=hashlib.sha256(raw).hexdigest();name=key+'-'+sha+'.json.gz';path=self.path/name;head=self.path/(key+'.head.json')
  old=json.loads(head.read_text()) if head.exists() else None
  if old and old['sha256']==sha:return
  if not path.exists():atomic(path,gzip.compress(raw,compresslevel=1,mtime=0))
  assert gzip.decompress(path.read_bytes())==raw
  atomic(head,canonical({'file':name,'sha256':sha,'saved_unix':time.time(),'complete':obj.get('complete',False),'index':obj.get('index')}))
  if old and old['file']!=name:(self.path/old['file']).unlink(missing_ok=True)
  self.last[key]=time.monotonic()
