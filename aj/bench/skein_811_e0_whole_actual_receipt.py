"""Freeze complete immutable e0 readout binding to actual normalized Jones."""
import json,pathlib,sys
from skein_811_terminal_alias_receipts import R,O,pin,checked
from skein_811_terminal_actual_endpoint_receipt import closure

def main():
 rows=[]
 for i in range(118,126):
  m=f'K811E0Diagonal{i}Aliases811';suffix='_repair1'if i in [118,124]else'_repair3'if i==125 else'';rows.append(checked(m,f'/tmp/{m}{suffix}.log'))
 rows +=[checked('K811E0DiagonalDomain811','/tmp/K811E0DiagonalDomain811.log'),checked('K811E0DiagonalLiteralAllNat811','/tmp/K811E0DiagonalLiteralAllNat811.log'),checked('K811E0WholeLiteralActual811','/tmp/K811E0WholeLiteralActual811_repair2.log')]
 # Producer replay is read-only: regenerate bytes in memory and compare.
 producer=R/'aj/bench/skein_811_e0_diagonal_literal_export.py';code=producer.read_text().replace('assert not p.exists();','').replace('p.write_text(s)','assert p.read_text()==s');old_argv=sys.argv.copy()
 for args in [[],['--remaining']]:
  sys.argv=[str(producer),*args];exec(compile(code,str(producer),'exec'),{'__file__':str(producer)})
 sys.argv=old_argv
 p=O/'skein_811_e0_whole1319_actual_lean_receipt.json'
 d=dict(schema='811.e0.whole1319.actual.kernel.receipt.v1',modules=rows,producers=[pin(producer),pin(R/'aj/bench/skein_811_e0_diagonal_allnat_export.py'),pin(R/'aj/bench/skein_811_e0_diagonal_kernel_batch.py')],auditor=pin(pathlib.Path(__file__)),immutable_packet=pin(R/'out/holonomic_source/parallel_811/actual_physical_e0_pullback_char0_recipe.json'),prerequisite_receipts=[pin(O/'skein_811_e0_main1068_literal_lean_receipt.json'),pin(O/'skein_811_e0_born55_literal_lean_receipt.json'),pin(O/'skein_811_physical_first_two_readouts1319_lean_receipt.json')],import_closure=closure(['JonesRec.Skein.K811E0WholeLiteralActual811']),kernel_passed=True,standard_axioms_only=True,all8_diagonal_leaf_exports_reproduce_bytes=True,actual_all_nat_denominator_guards_preserved=True,all11_signed_original_diagonal_aliases_proved=True,whole1319_immutable_char0_e0_readout_alias_proved=True,actual_normalized_p811_next_jones_equals_saved_e0_source1319_readout=True,source_block_sizes=[1068,174,55,11,11],actual_source_frame_future_profiles_arbitrary=True,no_source_zero_ann_or_recurrence_premise=True,actual_saved_color_readout_offsets=[1],full_C174_proved=False,higher_offsets_proved=False,symbolic_target_closure_proved=False,ann_all_proved=False)
 p.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(pin(p)))
if __name__=='__main__':main()
