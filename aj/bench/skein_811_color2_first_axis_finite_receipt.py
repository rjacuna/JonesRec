"""Freeze original literal scalar balance and actual finite strict-box telescope.
No full color2, higher-coordinate cancellation, or Ann claim is inferred.
"""
import json,pathlib
from skein_811_terminal_alias_receipts import R,O,pin,checked
from skein_811_terminal_actual_endpoint_receipt import closure
names=['K811Color2FirstAxisLiteral811','K811Color2FirstAxisFinite811']
logs=['/tmp/K811Color2FirstAxisLiteral811_repair2.log','/tmp/K811Color2FirstAxisFinite811_repair1.log']
p=O/'skein_811_color2_first_axis_finite_lean_receipt.json'
d=dict(schema='811.color2.first.axis.actual.strict.box.receipt.v1',modules=[checked(n,l)for n,l in zip(names,logs)],producer=pin(R/'aj/bench/skein_811_color2_first_axis_literal_export.py'),auditor=pin(pathlib.Path(__file__)),immutable_seed=pin(R/'out/holonomic_source/parallel_811/skein_811_color2_first_axis_moving_pole_seed.json'),prerequisite_receipts=[pin(O/'skein_811_color2_first_axis_state_lean_receipt.json')],import_closure=closure(['JonesRec.Skein.'+n for n in names]),failed_logs_preserved=[pin(pathlib.Path(x))for x in ['/tmp/K811Color2FirstAxisLiteral811.log','/tmp/K811Color2FirstAxisLiteral811_repair1.log','/tmp/K811Color2FirstAxisFinite811.log']],kernel_passed=True,standard_axioms_only=True,all7_immutable_scalar_leaves_bound=True,actual_strict_box_diagonal_contribution_telescope_proved=True,lower_and_upper_flux_boundaries_retained=True,all_three_higher_source_forcings_retained=True,strict_box_excludes_old_endpoint=True,new_color_faces_not_discarded=True,other3_pair_balances_proved=False,complete_moving_pole_color_row_proved=False,finite_sum_color2_proved=False,whole_W2_readout_proved=False,full_C174_proved=False,ann_all_proved=False)
p.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(pin(p)))
