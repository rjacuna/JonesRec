from pathlib import Path
import sys,tempfile,json,hashlib
r=Path('/Users/drakezhard/Projects/JonesRec');sys.path.insert(0,str(r/'aj'))
import factor_811_leading_scalar_matrix_export as matrix
import factor_811_leading_scalar_matrix_assembly as assembly
out=r/'out/mincert/8_11_leading_matrix05_root'
with tempfile.TemporaryDirectory(prefix='811_matrix02_replay_') as d:
 p=Path(d);matrix.ROOT=p;assembly.ROOT=p
 matrix.export(r/'out/mincert/8_11_A_valuation_leading_probe.json',5,p/'matrix.json',list(range(13)))
 assembly.export(5,p/'assembly.json')
 files=list((p/'lean').rglob('*.lean'));diffs=[str(f.relative_to(p)) for f in files if f.read_bytes()!=(r/f.relative_to(p)).read_bytes()]
 result={'compared_modules':len(files),'differences':diffs,'producer_pins':[{'path':'aj/'+n,'sha256':hashlib.sha256((r/'aj'/n).read_bytes()).hexdigest()} for n in ['factor_811_leading_scalar_matrix_export.py','factor_811_leading_scalar_matrix_assembly.py']]}
 (out/'producer_replay.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result));assert not diffs
