"""Audit actual next-Jones literal readout and its checked kernel prerequisites."""
import pathlib,json
from skein_811_terminal_alias_receipts import R,O,pin,checked
from skein_811_terminal_actual_endpoint_receipt import closure

def main():
 m='K811PhysicalJonesColorActual811';row=checked(m,f'/tmp/{m}_repair2.log');p=O/'skein_811_actual_next_jones_literal_lean_receipt.json';d=dict(schema='811.actual.next.jones.literal.readout.kernel.receipt.v1',module=row,prerequisite_receipts=[pin(O/'skein_811_actual_color_row174_lean_receipt.json')],import_closure=closure(['JonesRec.Skein.'+m]),receipt_auditor=pin(pathlib.Path(__file__)),compile_command=['python3','aj/memory_guard.py','--cwd','lean','--','lake','env','lean','-o',f'.lake/build/lib/lean/JonesRec/Skein/{m}.olean',f'JonesRec/Skein/{m}.lean'],kernel_passed=True,standard_axioms_only=True,actual_next_jones_literal_all_nat=True,old_born_diagonal_finite_boundaries_retained=True,no_scalar_terminal_source_zero_or_ann_premise=True,full_C174_operator_transport_proved=False,ann_all_proved=False);p.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(pin(p)));print(json.dumps(dict(import_modules=len(d['import_closure']))))
if __name__=='__main__':main()
