"""Original pinned seven-leaf scalar identity, kernel checked on actual box."""
import json,pathlib
from skein_811_terminal_alias_receipts import R,O,pin,checked
from skein_811_terminal_actual_endpoint_receipt import closure
p=O/'skein_811_color2_first_axis_balance_lean_receipt.json'
d=dict(schema='811.color2.first.axis.original.literal.balance.receipt.v1',modules=[checked('K811Color2FirstAxisLiteralBalance811','/tmp/K811Color2FirstAxisLiteralBalance811.log')],auditor=pin(pathlib.Path(__file__)),prerequisite_receipts=[pin(O/'skein_811_color2_first_axis_finite_lean_receipt.json')],import_closure=closure(['JonesRec.Skein.K811Color2FirstAxisLiteralBalance811']),kernel_passed=True,standard_axioms_only=True,original_scalar_leaf_balance_proved=True,actual_all_nat_strict_domain_proved=True,other3_pair_balances_proved=False,whole_W2_readout_proved=False,full_C174_proved=False,ann_all_proved=False)
p.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(pin(p)))
