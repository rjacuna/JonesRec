from pathlib import Path
import tempfile,sys,shutil,json,hashlib
root=Path('/Users/drakezhard/Projects/JonesRec');sys.path.insert(0,str(root/'aj/bench'))
import certificate_811_saved_unit_phi0_denominators as den
import certificate_811_saved_unit_phi0_actual as actual
import certificate_811_saved_unit_phi0_recipe_aliases as aliases
base=Path('out/holonomic_source/parallel_811')
with tempfile.TemporaryDirectory(prefix='811_saved_unit_extensions_') as d:
 dest=Path(d);(dest/base).mkdir(parents=True)
 for n in ['actual_saved_unit_phi0_binding_packet.json','actual_saved_unit_phi0_guard_factors.json','actual_integrated_third_core_eliminator_families.json']:shutil.copyfile(root/base/n,dest/base/n)
 for g in [den,actual,aliases]:g.ROOT=dest;g.main()
 files=list((dest/'lean').rglob('*.lean'));bad=[str(p.relative_to(dest)) for p in files if p.read_bytes()!=(root/p.relative_to(dest)).read_bytes()]
 result={'modules':len(files),'differences':bad};(root/base/'saved_unit_phi0_all_root/extension_replay.json').write_text(json.dumps(result,indent=2)+'\n');print(result);assert not bad and len(files)==79
