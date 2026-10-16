"""Profile an independent exact replay; not a fresh matrix benchmark."""
import cProfile,importlib.machinery,importlib.util,pstats,sys
from pathlib import Path
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'twobridge'))
from skein_store import Store
loader=importlib.machinery.SourceFileLoader('check_profile',str(root/'twobridge/certify_knot.sage'))
m=importlib.util.module_from_spec(importlib.util.spec_from_loader(loader.name,loader));loader.exec_module(m)
profile=cProfile.Profile();profile.enable()
m.verify_export(str(root/'inputs/profile_certificate.json'),Store('/results/profile.sqlite'))
profile.disable();profile.dump_stats('/results/check.pstats')
with open('/results/check_profile.txt','w') as f:pstats.Stats(profile,stream=f).strip_dirs().sort_stats('cumtime').print_stats(50)
