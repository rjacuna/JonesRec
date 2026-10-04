"""Original higher-coordinate source leaves bind to actual moving-pole source."""
import json,pathlib
from skein_811_terminal_alias_receipts import R,O,pin,checked
from skein_811_terminal_actual_endpoint_receipt import closure
p=O/'skein_811_color2_first_axis_source_alias_lean_receipt.json'
d=dict(schema='811.color2.first.axis.original.source.alias.receipt.v1',modules=[checked('K811Color2FirstAxisSourceAliases811','/tmp/K811Color2FirstAxisSourceAliases811_repair2.log')],auditor=pin(pathlib.Path(__file__)),prerequisite_receipts=[pin(O/'skein_811_color2_first_axis_packed_c3_split_lean_receipt.json'),pin(O/'skein_811_color2_moving_pole_actual_readout_lean_receipt.json')],import_closure=closure(['JonesRec.Skein.K811Color2FirstAxisSourceAliases811']),failed_logs_preserved=[pin(pathlib.Path('/tmp/K811Color2FirstAxisSourceAliases811.log')),pin(pathlib.Path('/tmp/K811Color2FirstAxisSourceAliases811_repair1.log'))],kernel_passed=True,standard_axioms_only=True,original_source_terms1_2_3_bound_to_literal0=True,actual_first_color_incoming_readout_bound=True,actual_original_domain_proved=False,actual_vector_flux_and_basis_bindings_proved=False,actual_vector_telescope_proved=False,whole_W2_readout_proved=False,full_C174_proved=False,ann_all_proved=False)
p.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(pin(p)))
