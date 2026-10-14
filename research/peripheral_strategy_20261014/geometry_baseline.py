"""Fresh full 5_2 U,V and slide construction in a private temporary store."""
import importlib.machinery
import importlib.util
import json
from pathlib import Path
import resource
import sys
import tempfile
import time
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'twobridge'))
loader = importlib.machinery.SourceFileLoader('categorical_geometry_baseline',
                                            str(ROOT/'twobridge/certify_knot.sage'))
module = importlib.util.module_from_spec(importlib.util.spec_from_loader(loader.name, loader))
loader.exec_module(module)
from skein_store import Store, digest
from annihilation_checks import implementation_manifest
from sage.all import matrix
from quantum_longitude import K
started = time.perf_counter()
geo = module.geometry('5_2')
with tempfile.TemporaryDirectory(prefix='categorical-geometric-') as folder:
    store = Store(Path(folder)/'private.sqlite')
    result = module.build(geo, store, implementation_manifest(), backend='merged')
elapsed = time.perf_counter()-started
archived = json.loads((ROOT/'aj/data/twist52_quantum_longitude_071db4f22c9015cb.json').read_text())
for slope in ('U', 'V'):
    assert matrix(K, result[slope]) == matrix(K, archived[slope])
record = {'knot': '5_2', 'full_U_V_and_required_slides_seconds': elapsed,
          'full_U_V_equal_archived_generic_actions': True,
          'result_sha256': digest(result), 'peak_rss_bytes': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
          'scope': 'fresh production geometry construction; private empty store; no operator or certificate replay'}
path = Path(__file__).with_name('geometry_baseline_5_2.json')
if path.exists():
    raise FileExistsError(path)
path.write_text(json.dumps(record, indent=2)+'\n')
print(json.dumps(record), flush=True)
