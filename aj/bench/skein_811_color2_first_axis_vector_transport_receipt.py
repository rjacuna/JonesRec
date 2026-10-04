"""Freeze complete actual first-pair transport and finite boundary retention."""
import json,pathlib
from skein_811_terminal_alias_receipts import R,O,pin,checked
from skein_811_terminal_actual_endpoint_receipt import closure
name='K811Color2FirstAxisVectorTransport811'
p=O/'skein_811_color2_first_axis_vector_transport_lean_receipt.json'
d=dict(schema='811.color2.first.axis.actual.vector.transport.receipt.v1',modules=[checked(name,'/tmp/'+name+'_repair2.log')],auditor=pin(pathlib.Path(__file__)),import_closure=closure(['JonesRec.Skein.'+name]),failed_logs_preserved=[pin(pathlib.Path('/tmp/'+name+'.log')),pin(pathlib.Path('/tmp/'+name+'_repair1.log'))],kernel_passed=True,standard_axioms_only=True,complete_actual_first_pair_row_transport_proved=True,all4_first_pair_coordinates_retained=True,actual_vector_flux_difference_proved=True,strict_old_box_finite_flux_proved=True,actual_top_n_and_bottom0_retained=True,original_saved_M1_aliases_proved=False,original_basis_and_coefficient_aliases_proved=False,complete_moving_pole_color_row_proved=False,whole_W2_readout_proved=False,full_C174_proved=False,ann_all_proved=False)
p.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(pin(p)))
