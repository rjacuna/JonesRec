"""Fresh-process exact vendor quantum-algebra benchmark on small knots.

The single source adapter injects the supplied triangulation at construction;
all upstream mathematical operations are otherwise unchanged. This is not a
colored-Jones certificate. Run from the repository with /usr/local/bin/sage.
"""
import argparse
import hashlib
import json
import logging
import os
from pathlib import Path
import resource
import sys
import time
import sage.all
from sage.repl.preparse import preparse
import snappy

ROOT = Path(__file__).resolve().parents[2]
parser = argparse.ArgumentParser()
parser.add_argument('mode', choices=('original', 'canonical'))
parser.add_argument('--knot', choices=('4_1', '5_2'), default='4_1')
parser.add_argument('--eliminate', action='store_true')
args = parser.parse_args()
vendor = ROOT / 'vendor/quantum-A-polynomial'
source = (vendor / 'main.sage').read_text()
old = 'self.knot_comp = snappy.Triangulation(knot)'
assert source.count(old) == 1
namespace = vars(sage.all).copy()
namespace['logger'] = logging.getLogger('categorical-triangulation-pilot')
logging.basicConfig(level=logging.ERROR)
start = time.perf_counter()
original = snappy.Manifold(args.knot)
supplied = (original.canonical_retriangulation()
            if args.mode == 'canonical' else snappy.Triangulation(original))
triangulation_seconds = time.perf_counter() - start
namespace['supplied_triangulation'] = supplied
exec(preparse(source.replace(old, 'self.knot_comp = supplied_triangulation.copy()')),
     namespace)
os.chdir(vendor)
start = time.perf_counter()
model = namespace['QuantumAPolynomial'](
    args.knot, finish_variable_elimination=args.eliminate)
construction_seconds = time.perf_counter() - start
start = time.perf_counter()
model.compute_skein_module()
compute_seconds = time.perf_counter() - start
relations = model.bulk_relations_in_alg
record = {
    'mode': args.mode, 'knot': args.knot, 'snappy': snappy.__version__,
    'vendor_sha256': hashlib.sha256(source.encode()).hexdigest(),
    'adapter': 'inject supplied triangulation; no mathematical source changes',
    'tetrahedra': supplied.num_tetrahedra(),
    'decorated_isosig': supplied.triangulation_isosig(),
    'triangulation_seconds': triangulation_seconds,
    'construction_seconds': construction_seconds,
    'compute_seconds': compute_seconds,
    'total_seconds': triangulation_seconds + construction_seconds + compute_seconds,
    'peak_rss_bytes': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    'g_algebra_generators': model.H.ngens(),
    'bulk_relations': len(relations),
    'bulk_relation_terms': sum(len(f.monomials()) for f in relations),
    'bulk_relation_strings': list(map(str, relations)),
    'full_elimination_requested': args.eliminate,
    'jones_identification_proved': False,
}
if args.eliminate:
    record['final_generators'] = list(map(str, model.quantum_A_poly_ideal.gens()))
suffix = '' if args.knot == '4_1' else '_' + args.knot
destination = Path(__file__).with_name('triangulation_' + args.mode + suffix + '.json')
if destination.exists():
    raise FileExistsError(destination)
destination.write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps(record), flush=True)
