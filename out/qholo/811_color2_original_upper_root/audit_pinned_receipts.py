import json,pathlib,hashlib,re,subprocess
root=pathlib.Path('/Users/drakezhard/Projects/JonesRec');start=root/'out/qholo/skein_811_color2_first_axis_upper_lean_receipt.json';pins={};seen=set();errors=[]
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
   if p.exists() and p.suffix=='.json' and 'receipt' in p.name:read(p)
  for v in x.values():walk(v)
 elif isinstance(x,list):
  for v in x:walk(v)
read(start)
for p in seen:pins[p]=digest(p)
accepted=[]
for receipt in seen:
 d=json.loads(receipt.read_text())
 for m in d.get('modules',[]):
  if not isinstance(m,dict) or not isinstance(m.get('log'),dict):continue
  lp=pathlib.Path(m['log']['path']);lp=lp if lp.is_absolute() else root/lp
  t=lp.read_text();axioms=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',t,re.S)
  if m.get('exit_code',0)!=0 or 'error:' in t or 'sorryAx' in t or (not axioms and m.get('axiom_reports')!=0):errors.append(['accepted_log',str(lp)])
  for a in axioms:
   if not set(re.findall(r'[A-Za-z_.]+',a))<={'propext','Classical.choice','Quot.sound'}:errors.append(['axioms',str(lp)])
  if not axioms:
   src=root/m['source']['path']
   if re.search(r'\b(theorem|axiom|sorry)\b',src.read_text()):errors.append(['unaudited_declaration',str(src)])
  accepted.append(m.get('module'))
tracked=set(subprocess.check_output(['git','ls-files','lean'],cwd=root,text=True).splitlines())
for p in pins:
 if p.suffix=='.lean' and p.is_relative_to(root/'lean'):
  for l in p.read_text().splitlines():
   if l.startswith('import JonesRec.'):
    q=root/'lean'/pathlib.Path(*l.split()[1].split('.')).with_suffix('.lean')
    if q not in pins and str(q.relative_to(root)) not in tracked:errors.append(['import_gap',str(q)])
out=root/'out/qholo/811_color2_original_upper_root';out.mkdir(exist_ok=True)
report={'start_receipt':str(start.relative_to(root)),'start_sha256':digest(start),'accepted_module_records':len(accepted),'verified_pins':len(pins),'receipts':[str(p.relative_to(root)) for p in sorted(seen)],'errors':errors,'ann_all_proved':False,'full_C174_operator_transport_proved':False}
(out/'dependency_audit.json').write_text(json.dumps(report,indent=2)+'\n')
(out/'verified_pins.json').write_text(json.dumps([{'path':str(p),'sha256':h} for p,h in sorted(pins.items())],indent=2)+'\n')
print(json.dumps({'pins':len(pins),'receipts':len(seen),'errors':errors},indent=2))

assert not errors
