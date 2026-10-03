"""Replay saved physical offset one with normalized scalar and flat products.

Run under memory_guard. This checks arithmetic representation changes against
an existing exact row; it is not an annihilation theorem.
"""
import argparse
import json
import sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'aj/bench'))
from sage.all import load,vector
from certificate_811_integrated_augmented_pullback import ActualFiber,BornFiber
from certificate_811_target_char0_controller import receipt_checked
from certificate_811_target_source_sparse_solve import validate_origins
from certificate_811_integrated_augmented_source_relations import origin
from flat_coefficient_gcd import install_flat_gcd
from flat_rational_matrix_action import FlatRowAction
from normalized_rational_solve import NormalizedRowAction
from monic_fraction_units import normalize_fraction_units as norm
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--bulk-lowering',action='store_true')
args=parser.parse_args()
action=FlatRowAction
if args.bulk_lowering:
    from bulk_flat_rational_matrix_action import BulkFlatRowAction
    action=BulkFlatRowAction
OUT=ROOT/'out/holonomic_source/parallel_811'
cache=OUT/'actual_raw9_parameter_fiber_char0_v_N.sobj'
reference=OUT/'actual_raw9_physical_pullback_char0_offset1.sobj'
for p in [cache,reference]:receipt_checked(p.with_suffix('.json'))
cached=load(str(cache));validate_origins(cached['report'],origin)
fiber=ActualFiber.__new__(ActualFiber);fiber.__dict__.update(cached['fiber_fields'])
fiber.born=BornFiber.__new__(BornFiber);fiber.born.__dict__.update(cached['born_fields']);fiber.born.o=fiber
F=fiber.F;install_flat_gcd(F)
fiber.row_multipliers={fiber.K:action(fiber.K),fiber.born.K:action(fiber.born.K),F:NormalizedRowAction(F)}
seed=vector(F,1319);seed[0]=1
row,recipe=fiber.pullback(seed)
old=load(str(reference));validate_origins(old['report'],origin)
if not fiber.row_multipliers[F].equal(row,old['row']):raise ArithmeticError('full saved row replay differs')
coordinates=0
for key in ['original_new_third_row174','original_third_flux174','original_combined_old_born3_box11','original_born3_flux11']:
 left,right=recipe[key],old['recipe'][key]
 if not fiber.row_multipliers[left.base_ring()].equal(left,right):raise ArithmeticError('saved recipe replay differs: '+key)
 coordinates+=len(left)
mutated=vector(F,list(row));mutated[0]+=1
if fiber.row_multipliers[F].equal(mutated,old['row']):raise ArithmeticError('row mutation escaped replay')
print(json.dumps(dict(status='normalized_char0_saved_offset1_arithmetic_replay',bulk_lowering=args.bulk_lowering,coordinates_checked=1319,recipe_coordinates_checked=coordinates,coefficient_mutations_rejected=1,ann_all_proved=False,inputs=[origin(cache),origin(reference)])),flush=True)
