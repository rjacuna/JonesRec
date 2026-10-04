import json,pathlib,hashlib
root=pathlib.Path('/Users/drakezhard/Projects/JonesRec');start=root/'out/holonomic_source/parallel_811/actual_unit18_all22_columns_kernel_gate.json';pins={};seen=set();errors=[]
def digest(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
def read(p):
 p=p.resolve()
 if p in seen:return
 seen.add(p)
 d=json.loads(p.read_text())
 if d.get('superseded') is True:return # Preserve snapshot hash; do not treat its old pins as current evidence.
 walk(d)
def walk(x):
 if isinstance(x,dict):
  if isinstance(x.get('exit_code'),int) and x['exit_code'] != 0:
   if isinstance(x.get('log'),str) and isinstance(x.get('log_sha256'),str):walk({'path':x['log'],'sha256':x['log_sha256']})
   return # Historical failed attempt: preserve log, do not accept source as a proof.
  if isinstance(x.get('module'),str) and x['module'].startswith('lean/') and x['module'].endswith('.lean') and isinstance(x.get('source_sha256'),str):
   walk({'path':x['module'],'sha256':x['source_sha256']})
   if isinstance(x.get('olean_sha256'),str):walk({'path':'lean/.lake/build/lib/lean/'+x['module'][5:-5]+'.olean','sha256':x['olean_sha256']})
  for key in ['source','log','olean']:
   if isinstance(x.get(key),str) and isinstance(x.get(key+'_sha256'),str):walk({'path':x[key],'sha256':x[key+'_sha256']})
  if isinstance(x.get('path'),str) and isinstance(x.get('sha256'),str):
   p=pathlib.Path(x['path']);p=p if p.is_absolute() else root/p
   if p in pins and pins[p]!=x['sha256']:errors.append(['conflicting_pin',str(p)])
   if p not in pins:
    if not p.exists():errors.append(['missing',str(p)])
    elif digest(p)!=x['sha256']:errors.append(['hash',str(p)])
   pins[p]=x['sha256']
   if '_superseded_collision' not in p.name and p.exists() and p.suffix=='.json' and ('receipt' in p.name or 'kernel_gate' in p.name):read(p)
  for v in x.values():walk(v)
 elif isinstance(x,list):
  for v in x:walk(v)
read(start)
read(root/'out/holonomic_source/parallel_811/unit18_all_columns_root/actual_C7_kernel_gate.json')
for p in sorted((root/'out/holonomic_source/parallel_811').glob('actual_unit18*_kernel_gate.json')):
 if 'and_shared_recipe' in p.name or 'shared_columns_1_3_5_7' in p.name or 'C3_actual_coefficient' in p.name or 'shared_recipe_leaves' in p.name or 'packed_leaves' in p.name:read(p)
out=root/'out/holonomic_source/parallel_811/unit18_all_columns_root';out.mkdir(exist_ok=True)
report={'start_receipt':str(start.relative_to(root)),'start_sha256':digest(start),'verified_pins':len(pins),'receipts':[str(p.relative_to(root)) for p in sorted(seen)],'errors':errors,'ann_all_proved':False,'full_C194_operator_transport_proved':False}
(out/'dependency_audit.json').write_text(json.dumps(report,indent=2)+'\n')
(out/'verified_pins.json').write_text(json.dumps([{'path':str(p),'sha256':h} for p,h in sorted(pins.items())],indent=2)+'\n')
print(json.dumps({'pins':len(pins),'receipts':len(seen),'errors':errors},indent=2))
