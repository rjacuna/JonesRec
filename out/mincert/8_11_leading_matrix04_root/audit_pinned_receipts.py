import pathlib,json,hashlib,subprocess,re
root=pathlib.Path('/Users/drakezhard/Projects/JonesRec');out=root/'out/mincert/8_11_leading_matrix04_root';out.mkdir(exist_ok=True)
pins={};errors=[];standard={'propext','Classical.choice','Quot.sound'}
def digest(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def pin(p,h):
 p=pathlib.Path(p);p=p if p.is_absolute() else root/p
 if p in pins and pins[p]!=h:errors.append(['conflict',str(p)])
 if p not in pins:
  if not p.exists():errors.append(['missing',str(p)])
  elif digest(p)!=h:errors.append(['hash',str(p)])
 pins[p]=h
sources=[]
for name in ['8_11_leading_A0_fourth_full_source_bank_checkpoint_inventory.json','8_11_leading_A0_full_scalar_matrix04_checkpoint_inventory.json']:
 p=root/'out/mincert'/name;pin(p,digest(p));d=json.loads(p.read_text())
 for key,val in d.items():
  if key.endswith('_sha256') and key[:-7] in d:pin(d[key[:-7]],val)
 for item in d.get('input_certificates',[]):pin(item['path'],item['sha256'])
 for rec in d['records']:
  for key,val in rec.items():
   if key.endswith('_sha256'):pin(rec[key[:-7]],val)
  for thm,axs in rec.get('axioms',{}).items():
   if not set(axs)<=standard:errors.append(['axioms',thm,axs])
  log=pathlib.Path(rec['log']).read_text()
  if 'sorryAx' in log or 'error:' in log:errors.append(['log',rec['log']])
  for ax in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log,re.S):
   if not set(re.findall(r'[A-Za-z_.]+',ax))<=standard:errors.append(['log_axioms',rec['log'],ax])
  sources.append(pathlib.Path(rec['source']))
tracked=set(subprocess.check_output(['git','ls-files'],cwd=root,text=True).splitlines());unaccounted=[]
for p in sources:
 for line in p.read_text().splitlines():
  if line.startswith('import JonesRec.'):
   q=root/'lean'/('/'.join(line.split()[1].split('.'))+'.lean')
   if str(q.relative_to(root)) not in tracked and q not in pins:unaccounted.append(str(q.relative_to(root)))
report={'verified_pins':len(pins),'checked_modules':len(sources),'errors':errors,'unaccounted_untracked_imports':sorted(set(unaccounted)),'actual_source_pairs_total':59,'window_divisibility_proved':False,'minimality_proved':False}
(out/'audit.json').write_text(json.dumps(report,indent=2)+'\n');(out/'pins.json').write_text(json.dumps([{'path':str(p),'sha256':h} for p,h in sorted(pins.items())],indent=2)+'\n');print(json.dumps(report,indent=2))

assert not errors and not unaccounted
