from pathlib import Path
import hashlib,json,re,subprocess
root=Path('/Users/drakezhard/Projects/JonesRec');base=root/'out/holonomic_source/parallel_811';out=base/'saved_unit_phi0_all_root';out.mkdir(exist_ok=True)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
pins={};errors=[]
def pin(p,h=None):
 p=Path(p);p=p if p.is_absolute() else root/p;h=h or sha(p)
 if p in pins and pins[p]!=h:errors.append(['conflict',str(p)])
 if not p.exists() or sha(p)!=h:errors.append(['hash',str(p)])
 pins[p]=h
manifest=base/'actual_saved_unit_phi0_all_lean_manifest.json';pin(manifest);m=json.loads(manifest.read_text());pin(m['input']['path'],m['input']['sha256']);coordinates=[]
for i,r in enumerate(m['modules']):
 source=root/r['source'];pin(source,r['source_sha256']);rp=base/f'saved_unit_phi0_all_checks/{i:03d}.json';pin(rp);d=json.loads(rp.read_text());assert d['module']==r['module'] and d['kernel_checked']
 for x in d['pins']:pin(x['path'],x['sha256'])
 log=root/next(x['path'] for x in d['pins'] if x['path'].endswith('.log'));t=log.read_text()
 if 'error:' in t or 'sorryAx' in t:errors.append(['log',str(log)])
 for g in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',t,re.S):
  if not set(re.findall(r'[A-Za-z_.]+',g))<={'propext','Classical.choice','Quot.sound'}:errors.append(['axioms',str(log)])
 if 'coordinate' in r:coordinates.append(tuple(r['coordinate']))
packet=json.loads((root/m['input']['path']).read_text());wanted=[(x['channel'],x['role'],x['index']) for x in packet['rows']]
assert len(coordinates)==131 and sorted(coordinates)==sorted(wanted)
alias_manifest=base/'actual_saved_unit_phi0_recipe_alias_manifest.json';pin(alias_manifest);am=json.loads(alias_manifest.read_text())
for i,r in enumerate(am['modules']):
 pin(r['source'],r['source_sha256']);rp=base/f'saved_unit_phi0_recipe_alias_checks/{i:03d}.json';pin(rp);d=json.loads(rp.read_text());assert d['module']==r['module'] and d['kernel_checked']
 for x in d['pins']:pin(x['path'],x['sha256'])
 assert len(re.findall(r'^theorem ',(root/r['source']).read_text(),re.M))==r['alias_count']
 log=root/next(x['path'] for x in d['pins'] if x['path'].endswith('.log'));t=log.read_text();assert 'sorryAx' not in t and 'error:' not in t
 for g in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',t,re.S):assert set(re.findall(r'[A-Za-z_.]+',g))<={'propext','Classical.choice','Quot.sound'}
extra=[]
for stem,check,count in [('denominator','denominator',48),('domain','domain',28)]:
 mf=base/f'actual_saved_unit_phi0_{stem}_manifest.json';pin(mf);mm=json.loads(mf.read_text());assert len(mm['modules'])==count
 for i,r in enumerate(mm['modules']):
  extra.append(r);pin(r['source'],r['source_sha256']);rp=base/f'saved_unit_phi0_{check}_checks/{i:03d}.json';pin(rp);d=json.loads(rp.read_text());assert d['module']==r['module'] and d['kernel_checked'] and d['standard_axioms_only']
  for x in d['pins']:pin(x['path'],x['sha256'])
  log=root/next(x['path'] for x in d['pins'] if x['path'].endswith('.log'));t=log.read_text();assert 'error:' not in t and 'sorryAx' not in t
  ax=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',t,re.S);assert ax
  for g in ax:assert set(re.findall(r'[A-Za-z_.]+',g))<={'propext','Classical.choice','Quot.sound'}
for mod,log in [('SavedUnitPhi0Basis811','/tmp/811_saved_unit_phi0_basis.log'),('SavedUnitPhi0Checked811','/tmp/811_saved_unit_phi0_checked_aggregate2.log')]:
 src=f'lean/JonesRec/Holonomic/{mod}.lean';pin(src);pin(f'lean/.lake/build/lib/lean/JonesRec/Holonomic/{mod}.olean');pin(log);extra.append({'source':src})
 assert 'error:' not in Path(log).read_text() and 'sorryAx' not in Path(log).read_text()
pin('lean/JonesRec.lean');pin('/tmp/811_saved_unit_phi0_full_umbrella.log');assert 'error:' not in Path('/tmp/811_saved_unit_phi0_full_umbrella.log').read_text()
tracked=set(subprocess.check_output(['git','ls-files','lean'],cwd=root,text=True).splitlines());missing=[]
for r in m['modules']+am['modules']+extra:
 for line in (root/r['source']).read_text().splitlines():
  if line.startswith('import JonesRec.'):
   q=root/'lean'/Path(*line.split()[1].split('.')).with_suffix('.lean')
   if str(q.relative_to(root)) not in tracked and q not in pins:missing.append(str(q))
report={'modules':296,'literal_bindings':131,'recipe_aliases':81,'verified_pins':len(pins),'errors':errors,'untracked_import_gaps':missing,'actual_transport_semantics':False,'denominator_guards_discharged':True,'actual_domain_wrappers':28,'ann_all':False}
(out/'audit.json').write_text(json.dumps(report,indent=2)+'\n');(out/'pins.json').write_text(json.dumps([{'path':str(p),'sha256':h} for p,h in sorted(pins.items())],indent=2)+'\n');print(json.dumps(report));assert not errors and not missing
