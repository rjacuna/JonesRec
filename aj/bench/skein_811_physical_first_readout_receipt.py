"""Freeze exact offset0/1 physical readouts in the unchanged1319 source."""
import pathlib,json
from skein_811_terminal_alias_receipts import R,O,pin,checked
from skein_811_terminal_actual_endpoint_receipt import closure

def main():
 names=[('K811WeightedBornMoment811','_repair1'),('K811ActualBornMoments811',''),('K811ActualBornReadout811','_repair1'),('K811PhysicalFirstReadout1319','')];p=O/'skein_811_physical_first_two_readouts1319_lean_receipt.json';d=dict(schema='811.actual.first.two.source1319.readouts.kernel.receipt.v1',modules=[checked(m,f'/tmp/{m}{suffix}.log')for m,suffix in names],prerequisite_receipts=[pin(O/'skein_811_actual_source_readout1319_lean_receipt.json')],import_closure=closure(['JonesRec.Skein.K811PhysicalFirstReadout1319']),receipt_auditor=pin(pathlib.Path(__file__)),kernel_passed=True,standard_axioms_only=True,actual_born55_constant_and_pole_banks_proved=True,actual_physical_shifted_readouts_offsets=[0,1],old_born_diagonal_source_blocks_retained=True,original_all_nat_guards_preserved=True,no_source_zero_ann_or_recurrence_premise=True,immutable_char0_e0_whole_output_aliases_proved=False,full_C174_operator_transport_proved=False,higher_offsets_proved=False,ann_all_proved=False);p.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(pin(p)))
if __name__=='__main__':main()
