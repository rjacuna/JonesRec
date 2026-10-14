"""Read-only presentation metrics; no skein contractions or certification."""
import json
import sys
from pathlib import Path
import snappy


def metrics(manifold):
    group = manifold.fundamental_group()
    return {
        'tetrahedra': manifold.num_tetrahedra(),
        'finite_vertices': manifold.has_finite_vertices(),
        'generators': len(group.generators()),
        'relator_letters': sum(map(len, group.relators())),
        'peripheral_word_lengths': [list(map(len, pair))
                                    for pair in group.peripheral_curves()],
    }


rows = []
for name in ('4_1', '5_2', '6_1', '8_11'):
    original = snappy.Manifold(name)
    canonical = original.canonical_retriangulation()
    row = {'knot': name, 'original': metrics(original),
           'canonical': metrics(canonical),
           'canonical_decorated_isosig': canonical.triangulation_isosig()}
    rows.append(row)
    print(json.dumps(row), flush=True)

receipt = {'scope': 'diagnostic presentation metrics; no quantum actions',
           'verified': False, 'snappy_version': snappy.__version__,
           'snappy_module': snappy.__file__, 'python': sys.executable,
           'invocation': '/usr/local/bin/sage -python research/peripheral_strategy_20261014/probe_snappy.py',
           'rows': rows}
destination = Path(__file__).with_name('snappy_metrics.json')
if destination.exists():
    raise FileExistsError(destination)
destination.write_text(json.dumps(receipt, indent=2) + '\n')
