from pathlib import Path
import tempfile,sys,shutil,json,hashlib
root=Path('/Users/drakezhard/Projects/JonesRec');sys.path.insert(0,str(root/'aj/bench'))
import certificate_811_saved_unit_phi0_all_lean as gen
base=Path('out/holonomic_source/parallel_811')
with tempfile.TemporaryDirectory(prefix='811_saved_unit_replay_') as d:
 dest=Path(d);(dest/base).mkdir(parents=True)
 for p in [root/base/'actual_saved_unit_phi0_binding_packet.json']+list((root/base).glob('actual_saved_unit_phi0_clear_[01]_*.json')):shutil.copyfile(p,dest/base/p.name)
 gen.ROOT=dest;gen.main();files=list((dest/'lean').rglob('*.lean'));bad=[str(p.relative_to(dest)) for p in files if p.read_bytes()!=(root/p.relative_to(dest)).read_bytes()]
 result={'modules':len(files),'differences':bad,'producer_sha256':hashlib.sha256((root/'aj/bench/certificate_811_saved_unit_phi0_all_lean.py').read_bytes()).hexdigest()};(root/base/'saved_unit_phi0_all_root/producer_replay.json').write_text(json.dumps(result,indent=2)+'\n');print(result);assert not bad and len(files)==215
