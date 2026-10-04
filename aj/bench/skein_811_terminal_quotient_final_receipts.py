"""Freeze the bounded final quotient stages and retained immutable producer inputs."""
import pathlib,json,hashlib
from skein_811_terminal_alias_receipts import checked,pin,R,O

def main():
 out=[]
 for c in [10,11]:
  m=f'K811PhysicalTerminalQuotient{c:02d}';modules=[]
  for s in ['Data']+[f'Products{k:02d}'for k in range(7)]+[f'Clearings{k:02d}'for k in range(7)]+['FinalGuards','Numerator','ProductSum','FractionSum','SumCommon','SourceRole','SignedCross','']:
   log=f'/tmp/{m}{s}_split.log'
   if c==10 and s in ['ProductSum','FractionSum','SumCommon','SourceRole']:log=f'/tmp/{m}_'+{'ProductSum':'product_sum','FractionSum':'fraction_sum','SumCommon':'sum_common','SourceRole':'source_role'}[s]+'.log'
   modules.append(checked(m+s,log))
  names=['actual_physical_e0_second_terminal_coefficient12.json','actual_physical_e0_second_terminal_coefficient12_common.json','actual_terminal_original_canonical_recovery_readback.json','actual_physical_e0_second_primitive_canonical_top.json','actual_physical_e0_second_primitive_source_schema.json','actual_physical_e0_pullback_char0_recipe.json']
  producers=['aliases','remaining_gate','numerator_packed','sum_split','final_transport','signed_packed'];p=O/f'skein_811_terminal_quotient{c:02d}_full_lean_receipt.json';p.write_text(json.dumps(dict(schema='811.terminal.quotient.final.full.kernel.receipt.v1',modules=modules,producer_inputs=[pin(R/'out/holonomic_source/parallel_811'/n)for n in names],producers=[pin(R/f'aj/bench/skein_811_terminal_quotient_{s}.py')for s in producers],auditor=pin(pathlib.Path(__file__)),prerequisite_receipts=[pin(O/'skein_811_original_F_flat_actual_lean_receipt.json'),pin(O/'skein_811_terminal_sparse_batch_lean_receipt.json')],preserved_failed_assembly_log=pin(O/f'{m}_failed_assembly_guard.log'),kernel_passed=True,standard_axioms_only=True,original_denominator_guards_retained=True,large_numerator_sum_and_final_cross_packed=True,opaque_source_and_fraction_sum_transport=True,terminal_coefficient_complete=False,ann_all_proved=False),indent=2)+'\n');out.append(pin(p));print(json.dumps(pin(p)))
 p=O/'skein_811_terminal_quotient_all12_lean_receipt.json';ps=[O/'skein_811_terminal_quotient00_05_lean_receipt.json',O/'skein_811_terminal_quotient06_full_lean_receipt.json']+[O/f'skein_811_terminal_quotient{c:02d}_split_lean_receipt.json'for c in range(7,10)]+[R/x['path']for x in out];p.write_text(json.dumps(dict(schema='811.terminal.quotient.all12.kernel.receipt.v1',receipts=list(map(pin,ps)),auditor=pin(pathlib.Path(__file__)),kernel_passed=True,standard_axioms_only=True,all12_signed_quotient_aliases_checked=True,terminal_coefficient_complete=False,ann_all_proved=False),indent=2)+'\n');print(json.dumps(pin(p)))
if __name__=='__main__':main()
