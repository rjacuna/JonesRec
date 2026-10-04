"""Freeze passed squared-index actual matrix; retain failed concrete wrapper."""
import json,pathlib
from skein_811_terminal_alias_receipts import R,O,pin,checked
from skein_811_terminal_actual_endpoint_receipt import closure
name='K811Color2FirstAxisIncidentFlat811'
p=O/'skein_811_color2_first_axis_incident_flat_lean_receipt.json'
d=dict(schema='811.color2.first.axis.actual.incident.flat.receipt.v1',modules=[checked(name,'/tmp/'+name+'.log')],auditor=pin(pathlib.Path(__file__)),prerequisite_receipts=[pin(O/'skein_811_color2_first_axis_vector_transport_lean_receipt.json')],import_closure=closure(['JonesRec.Skein.'+name]),kernel_passed=True,standard_axioms_only=True,positive_leaf_negative_node_squared_index_binding_proved=True,complete_actual_first_incident_matrix_proved=True,actual_squared_index_vector_flux_transport_proved=True,first_index_domain='k1<n',unchanged_actual_tail_coordinates_retained=True,original_saved_M1_rational_aliases_proved=False,original_coefficient_basis_aliases_proved=False,full_moving_pole_finite_contraction_proved=False,whole_W2_readout_proved=False,ann_all_proved=False)
p.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(pin(p)))
f=O/'skein_811_color2_first_axis_original_vector_failed_gate.json'
e=dict(schema='811.color2.first.axis.original.vector.failed.gate.v1',source=pin(R/'lean/JonesRec/Skein/K811Color2FirstAxisOriginalVector811.lean'),log=pin(pathlib.Path('/tmp/K811Color2FirstAxisOriginalVector811.log')),guard_status=pin(R/'out/memory_guard.jsonl.4b807e98-4a0c-4b24-954b-e3b54fd816c1.status.json'),tool_exit_code=1,kernel_passed=False,failure='original_flux_upper_zero branches01/10/11: simp only left Fin.mk equality tests unreduced; downstream upper theorem consequently reports sorryAx',actual_original_flux_difference_reported_standard_axioms=True,actual_original_finite_flux_reported_standard_axioms=True,module_accepted_for_integration=False,no_restart_per_root_instruction=True)
f.write_text(json.dumps(e,indent=2)+'\n');print(json.dumps(pin(f)))
