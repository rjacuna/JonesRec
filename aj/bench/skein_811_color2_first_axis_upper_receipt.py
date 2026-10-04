"""Original term5 upper cancellations with original denominator domains."""
import json,pathlib
from skein_811_terminal_alias_receipts import R,O,pin,checked
from skein_811_terminal_actual_endpoint_receipt import closure
p=O/'skein_811_color2_first_axis_upper_lean_receipt.json'
d=dict(schema='811.color2.first.axis.original.upper.coefficient.receipt.v1',modules=[checked('K811Color2FirstAxisUpper811','/tmp/K811Color2FirstAxisUpper811.log')],producer=pin(R/'aj/bench/skein_811_color2_first_axis_upper_export.py'),auditor=pin(pathlib.Path(__file__)),prerequisite_receipts=[pin(O/'skein_811_color2_first_axis_original_actual_lean_receipt.json')],import_closure=closure(['JonesRec.Skein.K811Color2FirstAxisUpper811']),kernel_passed=True,standard_axioms_only=True,original_term5_numerators1_2_3_zero_at_upper=True,actual_upper_normalized_denominators_nonzero=True,actual_upper_original_preproduct_guards_nonzero=True,qgeneric_only=True,actual_vector_flux_bindings_proved=False,complete_moving_pole_finite_reduction_proved=False,whole_W2_readout_proved=False,full_C174_proved=False,ann_all_proved=False)
p.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(pin(p)))
