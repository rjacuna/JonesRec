from pathlib import Path
import sys,tempfile,json,hashlib
r=Path('/Users/drakezhard/Projects/JonesRec');sys.path.insert(0,str(r/'aj'))
import factor_811_leading_constant_alias_export as alias
out=r/'out/mincert/8_11_leading_source05_root'
with tempfile.TemporaryDirectory(prefix='811_matrix01_replay_') as d:
 p=Path(d);alias.ROOT=p
 for i,n in enumerate(['8_11_A_leading_source_full_matrix_step5_certificate.json']):alias.export(r/'out/mincert'/n,p/f'alias{i}.json')
 diffs=[];files=list((p/'lean').rglob('*.lean'))
 for f in files:
  q=r/f.relative_to(p)
  if f.read_bytes()!=q.read_bytes():diffs.append(str(q.relative_to(r)))
 result={'compared_modules':len(files),'differences':diffs,'producer_pins':[{'path':'aj/'+n,'sha256':hashlib.sha256((r/'aj'/n).read_bytes()).hexdigest()} for n in ['factor_811_leading_constant_alias_export.py']]}
 (out/'producer_replay.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))

assert not diffs
