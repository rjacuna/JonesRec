"""Freeze the narrowly repaired original moving-pole vector flux module."""
import json,pathlib
from skein_811_terminal_alias_receipts import R,O,pin,checked
from skein_811_terminal_actual_endpoint_receipt import closure
name='K811Color2FirstAxisOriginalVector811'
p=O/'skein_811_color2_first_axis_original_vector_lean_receipt.json'
historical=pin(O/'failure_sources'/f'{name}_initial.lean')
assert historical['sha256']=='05bc1d76f1dddaae4cbd5174c9c743b3e79ffc62a88823d3c52429dde10c6a5c'
d=dict(schema='811.color2.first.axis.original.vector.receipt.v1',modules=[checked(name,'/tmp/'+name+'_repair1.log')],auditor=pin(pathlib.Path(__file__)),prerequisite_receipts=[pin(O/'skein_811_color2_first_axis_vector_transport_lean_receipt.json'),pin(O/'skein_811_color2_first_axis_upper_lean_receipt.json')],import_closure=closure(['JonesRec.Skein.'+name]),historical_failure_receipt=pin(O/'skein_811_color2_first_axis_original_vector_failed_gate.json'),historical_source_resolves_old_receipt_pin=historical,historical_log=pin(pathlib.Path('/tmp/'+name+'.log')),repair_scope='Only three original_flux_upper_zero Fin.mk equality branches; change to a single literal fraction then existing numerator theorem.',kernel_passed=True,standard_axioms_only=True,all4_original_term5_flux_entries_retained=True,term5_positive_flux_sign_retained=True,original_upper_flux_vector_zero_proved=True,actual_original_upper_weighted_state_zero_proved=True,actual_original_flux_difference_proved=True,actual_original_strict_box_finite_flux_proved=True,genuine_top_n_and_bottom0_retained=True,no_endpoint_n_transport_assumed=True,old_singular_face_n_and_new_faces_separate=True,original_saved_M1_rational_aliases_proved=False,original_coefficient_basis_aliases_proved=False,whole_moving_pole_finite_contraction_proved=False,whole_W2_readout_proved=False,full_C174_proved=False,ann_all_proved=False)
p.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(pin(p)))
