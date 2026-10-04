import json,pathlib,hashlib
root=pathlib.Path('/Users/drakezhard/Projects/JonesRec');start=root/'out/holonomic_source/parallel_811/actual_unit17_C17_and_shared_recipe_kernel_gate.json';pins={};seen=set();errors=[]
def digest(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
def read(p):
 p=p.resolve()
 if p in seen:return
 seen.add(p);walk(json.loads(p.read_text()))
def walk(x):
 if isinstance(x,dict):
  if isinstance(x.get('path'),str) and isinstance(x.get('sha256'),str):
   p=pathlib.Path(x['path']);p=p if p.is_absolute() else root/p
   if p in pins and pins[p]!=x['sha256']:errors.append(['conflicting_pin',str(p)])
   if p not in pins:
    if not p.exists():errors.append(['missing',str(p)])
    elif digest(p)!=x['sha256']:errors.append(['hash',str(p)])
   pins[p]=x['sha256']
   if p.exists() and p.suffix=='.json' and ('receipt' in p.name or 'kernel_gate' in p.name):read(p)
  for v in x.values():walk(v)
 elif isinstance(x,list):
  for v in x:walk(v)
read(start)
out=root/'out/holonomic_source/parallel_811/unit17_C17_actual_root';out.mkdir(exist_ok=True)
report={'start_receipt':str(start.relative_to(root)),'start_sha256':digest(start),'verified_pins':len(pins),'receipts':[str(p.relative_to(root)) for p in sorted(seen)],'errors':errors,'ann_all_proved':False,'full_C174_operator_transport_proved':False}
(out/'dependency_audit.json').write_text(json.dumps(report,indent=2)+'\n')
(out/'verified_pins.json').write_text(json.dumps([{'path':str(p),'sha256':h} for p,h in sorted(pins.items())],indent=2)+'\n')
print(json.dumps({'pins':len(pins),'receipts':len(seen),'errors':errors},indent=2))
