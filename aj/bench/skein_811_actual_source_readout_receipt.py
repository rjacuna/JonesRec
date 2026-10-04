"""Freeze the exact next-color old-box readout in the unchanged source1319."""
import pathlib,json
from skein_811_terminal_alias_receipts import R,O,pin,checked
from skein_811_terminal_actual_endpoint_receipt import closure

def main():
 m='K811PhysicalSourceReadoutActual811';p=O/'skein_811_actual_source_readout1319_lean_receipt.json';d=dict(schema='811.actual.source1319.next.readout.kernel.receipt.v1',module=checked(m,f'/tmp/{m}_repair1.log'),prerequisite_receipts=[pin(O/'skein_811_actual_next_jones_literal_lean_receipt.json')],import_closure=closure(['JonesRec.Skein.'+m]),receipt_auditor=pin(pathlib.Path(__file__)),kernel_passed=True,standard_axioms_only=True,actual_old_box_serialized=True,actual_next_jones_equals_serialized_old_plus_born=True,born_and_diagonal_terms_retained=True,born55_literal_decomposition_proved=False,full_C174_operator_transport_proved=False,ann_all_proved=False);p.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(pin(p)))
if __name__=='__main__':main()
