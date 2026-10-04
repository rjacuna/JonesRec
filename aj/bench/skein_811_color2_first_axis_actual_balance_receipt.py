"""Full original scalar coefficient balances on proved actual index domain."""
import json,pathlib
from skein_811_terminal_alias_receipts import R,O,pin,checked
from skein_811_terminal_actual_endpoint_receipt import closure
p=O/'skein_811_color2_first_axis_original_actual_lean_receipt.json'
names=['K811Color2FirstAxisOriginalActual811','K811Color2FirstAxisFactorAway811']
d=dict(schema='811.color2.first.axis.original.actual.coefficient.balances.receipt.v1',modules=[checked(n,'/tmp/'+n+'.log')for n in names],auditor=pin(pathlib.Path(__file__)),prerequisite_receipts=[pin(O/'skein_811_color2_first_axis_original_guards_lean_receipt.json')],import_closure=closure(['JonesRec.Skein.'+n for n in names]),kernel_passed=True,standard_axioms_only=True,original_components1_2_3_scalar_balances_at_actual_indices=True,original_den_common_premises_discharged=True,qgeneric_only=True,actual_factor_domain_away_first_diagonal_proved=True,original_preproduct_guards_retained=True,actual_vector_flux_bindings_proved=False,complete_moving_pole_finite_reduction_proved=False,whole_W2_readout_proved=False,full_C174_proved=False,ann_all_proved=False)
p.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(pin(p)))
