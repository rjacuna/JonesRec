"""Storage migration only: does not evaluate any diagram event."""
import sys,time,json,resource,gc
from pathlib import Path
base=Path('/Users/drakezhard/Projects/JonesRec');code=base/'research/symbolic_fusion_runtime_20261017';old=base/'research/symbolic_color_fusion_63_20261017'
sys.path[:0]=[str(code),str(base/'twobridge')]
import checkpoints as C
from legacy import import_phase
from resources import source_pin,peak_bytes
from run import freeze_sources
root=code/('migration_63_'+str(time.time_ns()));root.mkdir();design=root/'design.json';C.atomic(design,(old/'design.json').read_bytes())
pin=source_pin(code/'run.py',[code,base/'twobridge'],[design]);freeze_sources(pin,root/'source')
store=C.Store(root/'checkpoints',pin);original=store.save_rows

def progress(key,rows,meta,payload='states'):
 def traced():
  for n,row in enumerate(rows,1):
   if n%8192==0:print(json.dumps({'phase':key,'converted_rows':n,'elapsed':time.monotonic()-start,'peak_bytes':peak_bytes()}),flush=True)
   yield row
 return original(key,traced(),meta,payload)
store.save_rows=progress
start=time.monotonic()
try:
 for path in sorted((old/'checkpoints').glob('*.head.json')):import_phase(old,path.name[:-10],store)
 converted=time.monotonic()-start;restore_start=time.monotonic();loaded=store.load('U-left');restored=time.monotonic()-restore_start
 if not loaded['complete'] or loaded['index']!=60 or len(loaded['states'])!=214416:raise ValueError('wrong migrated frontier')
 if any(len(state)!=len(loaded['colors'])-1 for state in loaded['states']):raise ValueError('boundary shape')
 receipt={'storage_migration_only':True,'diagram_events_executed':0,'original_untouched':True,'rows_restored':len(loaded['states']),'index':loaded['index'],'complete_half':loaded['complete'],'import_seconds':converted,'full_restore_seconds':restored,'peak_rss_bytes':peak_bytes(),'AWS_used':False}
 C.atomic(root/'verified.json',C.canonical(receipt));print(json.dumps(receipt),flush=True);print('RESULTS '+str(root),flush=True)
finally:store.close()
