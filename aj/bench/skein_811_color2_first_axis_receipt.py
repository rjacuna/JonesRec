"""Freeze checked actual first-axis color2 seeds, never a full W2/Ann claim."""
import json,pathlib
from skein_811_terminal_alias_receipts import R,O,pin,checked
from skein_811_terminal_actual_endpoint_receipt import closure
names=['K811Color2FirstAxisMovingPole811','K811Color2FirstAxisMovingPoleActual811']
logs=['/tmp/K811Color2FirstAxisMovingPole811_repair2.log','/tmp/K811Color2FirstAxisMovingPoleActual811_repair2.log']
p=O/'skein_811_color2_first_axis_seed_lean_receipt.json'
d=dict(schema='811.color2.first.axis.checked.scalar.seed.receipt.v1',modules=[checked(n,l)for n,l in zip(names,logs)],producers=[pin(R/'aj/bench/skein_811_color2_first_axis_seed.py'),pin(R/'aj/bench/skein_811_color2_first_axis_lean_export.py')],auditor=pin(pathlib.Path(__file__)),immutable_seed=pin(R/'out/holonomic_source/parallel_811/skein_811_color2_first_axis_moving_pole_seed.json'),import_closure=closure(['JonesRec.Skein.'+n for n in names]),failed_logs_preserved=[pin(pathlib.Path(x))for x in ['/tmp/K811Color2FirstAxisMovingPole811.log','/tmp/K811Color2FirstAxisMovingPole811_repair1.log','/tmp/K811Color2FirstAxisMovingPoleActual811.log','/tmp/K811Color2FirstAxisMovingPoleActual811_repair1.log']],kernel_passed=True,standard_axioms_only=True,actual_strict_first_axis_domain_proved=True,actual_upper_flux_factor_and_zero_proved=True,actual_weighted_state_lift_proved=False,immutable_literal_aliases_proved=False,other3_pair_balances_proved=False,lower_and_new_color_faces_not_discarded=True,finite_sum_color2_proved=False,whole_W2_readout_proved=False,full_C174_proved=False,ann_all_proved=False)
p.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(pin(p)))
