"""Freeze actual physical moving-pole source binding, not full color2."""
import json,pathlib
from skein_811_terminal_alias_receipts import R,O,pin,checked
from skein_811_terminal_actual_endpoint_receipt import closure
p=O/'skein_811_color2_moving_pole_actual_readout_lean_receipt.json'
d=dict(schema='811.color2.moving.pole.actual.first.color.readout.receipt.v1',modules=[checked('K811Color2MovingPoleColorReadout811','/tmp/K811Color2MovingPoleColorReadout811.log')],auditor=pin(pathlib.Path(__file__)),prerequisite_receipts=[pin(O/'skein_811_color2_first_axis_balance_lean_receipt.json')],import_closure=closure(['JonesRec.Skein.K811Color2MovingPoleColorReadout811']),kernel_passed=True,standard_axioms_only=True,actual_first_color_moving_pole_readout_bound=True,all16_original_state_coordinates_retained=True,original_outside_factor_retained=True,strict_first_box_and_other_old_endpoints_retained=True,complete_moving_pole_finite_reduction_proved=False,finite_sum_color2_proved=False,whole_W2_readout_proved=False,full_C174_proved=False,ann_all_proved=False)
p.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(pin(p)))
