"""Opt-in boundary profiling; never alters arithmetic or mathematical identities."""
import contextlib,importlib.util,json,os,sys,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'twobridge'))
import skein_store as S
import parallel_backend as B

OUTPUT=Path(sys.argv[sys.argv.index('--directory')+1]);OUTPUT.mkdir(parents=True,exist_ok=True)
COUNTERS={};PID=os.getpid()

def add(name,wall,cpu):
    global PID,COUNTERS
    if PID!=os.getpid():PID=os.getpid();COUNTERS={}
    x=COUNTERS.setdefault(name,{'calls':0,'wall':0.,'cpu':0.})
    x['calls']+=1;x['wall']+=wall;x['cpu']+=cpu

def emit(kind):
    if PID!=os.getpid():return
    with (OUTPUT/f'profile-{PID}.jsonl').open('a') as f:
        f.write(json.dumps({'kind':kind,'pid':PID,'counters':COUNTERS})+'\n')

connect=S.Store.connect
@contextlib.contextmanager
def measured_connect(self):
    a=time.perf_counter();c=time.process_time()
    try:
        with connect(self) as db:yield db
    finally:add('store_connection_scope',time.perf_counter()-a,time.process_time()-c)
S.Store.connect=measured_connect
for name in ('transact','merge','get','slots','event'):
    def wrap(original,label):
        def measured(*args,**kwargs):
            a=time.perf_counter();c=time.process_time()
            try:return original(*args,**kwargs)
            finally:add(label,time.perf_counter()-a,time.process_time()-c)
        return measured
    setattr(S.Store,name,wrap(getattr(S.Store,name),'store_'+name))
execute=B._execute

def measured_execute(pair):
    a=time.perf_counter();c=time.process_time()
    try:return execute(pair)
    finally:
        add('worker_job',time.perf_counter()-a,time.process_time()-c);emit('worker_job_end')
B._execute=measured_execute
try:
    spec=importlib.util.spec_from_file_location('profiled_benchmark',Path(__file__).resolve().parents[2]/'deployment/aws_sage/run_frozen_benchmark.py')
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);module.main()
finally:emit('parent_end')
