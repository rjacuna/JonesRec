"""Freeze bounded C3 split proofs and exact original declaration replay."""
import json,pathlib,re
from skein_811_terminal_alias_receipts import R,O,pin,checked
from skein_811_terminal_actual_endpoint_receipt import closure
B='K811Color2FirstAxisPacked/FULLINCIDENT_N_1_C3Split/'
names=['Data']+[f'Cross{i:02d}'for i in range(19)]+['Sum','Assembly']
rows=[checked(B+n,'/tmp/K811Color2FirstAxisPacked_C3Split_'+n+'.log')for n in names]
original=R/'lean/JonesRec/Skein/K811Color2FirstAxisPacked/FULLINCIDENT_N_1_C3.lean'
data=R/'lean/JonesRec/Skein/K811Color2FirstAxisPacked/FULLINCIDENT_N_1_C3Split/Data.lean'
ns='JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3'
assert data.read_text()==original.read_text().split('theorem cross_zero')[0].replace(ns,ns+'Split')+'end '+ns+'Split\n'
peak=max(json.loads((R/m['guard_status']['path']).read_text())['peak_footprint_bytes']for m in rows)
p=O/'skein_811_color2_first_axis_packed_c3_split_lean_receipt.json'
d=dict(schema='811.color2.first.axis.c3.bounded.kernel.receipt.v1',modules=rows,producer=pin(R/'aj/bench/skein_811_color2_first_axis_c3_split.py'),controller=pin(R/'aj/bench/skein_811_color2_first_axis_c3_batch.py'),auditor=pin(pathlib.Path(__file__)),manifest=pin(data.parent/'manifest.json'),prerequisite_receipts=[pin(O/'skein_811_color2_first_axis_packed_c12_lean_receipt.json')],import_closure=closure(['JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Assembly']),original_failed_source=pin(original),original_failed_log=pin(pathlib.Path('/tmp/K811Color2FirstAxisPacked_N1_C3.log')),original_failed_status=pin(R/'out/memory_guard.jsonl.0fd2d8dc-0921-4f21-829e-ea65d3e37bf0.status.json'),controller_failed_logs=[pin(pathlib.Path('/tmp/skein_811_color2_first_axis_c3_batch1.log')),pin(pathlib.Path('/tmp/skein_811_color2_first_axis_c3_batch1_repair1.log'))],split_data_matches_original_declarations=True,kernel_passed=True,standard_axioms_only=True,maximum_split_gate_physical_footprint_bytes=peak,unchanged_original19fractions_common_preproduct_guards=True,actual_original_domain_proved=False,actual_vector_telescope_proved=False,whole_W2_readout_proved=False,full_C174_proved=False,ann_all_proved=False)
p.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(pin(p)))
