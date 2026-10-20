import sys,json,time
from pathlib import Path
base=Path('/Users/drakezhard/Projects/JonesRec/research/symbolic_fusion_runtime_20261017')
sys.path[:0]=[str(base/'experiment_drivers'),str(base)]
from promote_migrated_store import promote
from checkpoints import Store,atomic,canonical
source=base/'final_tuning_1792212380619841000/5_2/optimized_default';target=base/('promotion_test_'+str(time.time_ns()))
promote(source,target)
a=Store(source/'checkpoints',json.loads((source/'checkpoints/identity.json').read_text()));b=Store(target/'checkpoints',json.loads((target/'checkpoints/identity.json').read_text()))
try:
 n=0
 for path in (source/'checkpoints').glob('*.head.json'):
  key=path.name[:-10];old=a.load(key);new=b.load(key)
  for field in ('states','weights','colors','index','complete'):
   if old.get(field)!=new.get(field):raise ValueError((key,field))
  n+=1
 atomic(target/'verified.json',canonical({'phases_verified':n,'exact_equal':True,'different_identity':a.identity!=b.identity,'source_retained':True}))
 print('VERIFIED',n,flush=True)
finally:a.close();b.close()
