"""Freeze actual weighted-state lift and original regular boundary laws."""
import json,pathlib
from skein_811_terminal_alias_receipts import R,O,pin,checked
from skein_811_terminal_actual_endpoint_receipt import closure
names=['K811Color2FirstAxisState811','K811Color2FirstAxisBoundary811']
p=O/'skein_811_color2_first_axis_state_lean_receipt.json'
d=dict(schema='811.color2.first.axis.actual.state.seed.receipt.v1',modules=[checked(n,'/tmp/'+n+'.log')for n in names],auditor=pin(pathlib.Path(__file__)),prerequisite_receipts=[pin(O/'skein_811_color2_first_axis_seed_lean_receipt.json')],import_closure=closure(['JonesRec.Skein.'+n for n in names]),kernel_passed=True,standard_axioms_only=True,actual_moving_pole_diagonal_state_contribution_proved=True,all_three_higher_source_forcings_retained=True,actual_upper_flux_denominator_ne_proved=True,actual_lower_flux_coefficient_nonzero_proved=True,complete_moving_pole_color_row_proved=False,other3_pair_balances_proved=False,finite_sum_color2_proved=False,whole_W2_readout_proved=False,full_C174_proved=False,ann_all_proved=False)
p.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(pin(p)))
