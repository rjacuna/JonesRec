"""Freeze full55 born-bank saved literal aliases, including allNat guards."""
import json,pathlib
from skein_811_terminal_alias_receipts import R,O,pin,checked
from skein_811_terminal_actual_endpoint_receipt import closure
p=O/'skein_811_e0_born55_literal_lean_receipt.json'
d=dict(schema='811.e0.born55.literal.kernel.receipt.v1',modules=[checked('K811E0BornScalarAliases811','/tmp/K811E0BornScalarAliases811.log'),checked('K811E0BornLiteralAliases811','/tmp/K811E0BornLiteralAliases811_repair4.log'),checked('K811E0BornLiteralAllNat811','/tmp/K811E0BornLiteralAllNat811.log')],producers=[pin(R/'aj/bench/skein_811_e0_born_literal_export.py'),pin(R/'aj/bench/skein_811_e0_born_row_export.py')],auditor=pin(pathlib.Path(__file__)),immutable_packet=pin(R/'out/holonomic_source/parallel_811/actual_physical_e0_pullback_char0_recipe.json'),prerequisite_receipts=[pin(O/'skein_811_e0_main1068_literal_lean_receipt.json')],import_closure=closure(['JonesRec.Skein.K811E0BornLiteralAllNat811']),kernel_passed=True,standard_axioms_only=True,born55_saved_literal_alias_proved=True,original_raw_denominator_factors_nonzero_all_nat=True,diagonal11_alias_proved=False,whole1319_alias_proved=False,full_C174_proved=False,ann_all_proved=False)
p.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(pin(p)))
