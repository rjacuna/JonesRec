"""Original127 factor guard identities plus actual allNat nonzero domains."""
import json,pathlib
from skein_811_terminal_alias_receipts import R,O,pin,checked
from skein_811_terminal_actual_endpoint_receipt import closure
manifest=O/'skein_811_color2_first_axis_guard_manifest.json';records=json.loads(manifest.read_text())['records']
mods=[checked('K811Color2FirstAxisFactorDomain811','/tmp/K811Color2FirstAxisFactorDomain811.log')]
for r in records:
 m=r['module'];log='/tmp/'+m+('_repair1'if m=='K811Color2FirstAxisC1CommonGuards811'else'')+'.log';mods.append(checked(m,log))
p=O/'skein_811_color2_first_axis_original_guards_lean_receipt.json'
d=dict(schema='811.color2.first.axis.original127guards.kernel.receipt.v1',modules=mods,manifest=pin(manifest),auditor=pin(pathlib.Path(__file__)),producers=[pin(R/'aj/bench/skein_811_color2_first_axis_guard_factor.py'),pin(R/'aj/bench/skein_811_color2_first_axis_all_guard_factor.py'),pin(R/'aj/bench/skein_811_color2_first_axis_guard_export.py')],controller=pin(R/'aj/bench/skein_811_color2_first_axis_guard_batch.py'),inputs=[pin(R/'out/holonomic_source/parallel_811/skein_811_color2_first_axis_guard_factors.json'),pin(R/'out/holonomic_source/parallel_811/skein_811_color2_first_axis_all_guard_factors.json')],prerequisite_receipts=[pin(O/'skein_811_color2_first_axis_source_alias_lean_receipt.json')],import_closure=closure(['JonesRec.Skein.'+r['module']for r in records]),failed_common_log=pin(pathlib.Path('/tmp/K811Color2FirstAxisC1CommonGuards811.log')),kernel_passed=True,standard_axioms_only=True,original_guard_addresses=127,original_preproduct_guards=67,original_term_denominators=57,original_common_denominators=3,actual_all_nat_strict_first_box_nonzero_proved=True,qgeneric_only=True,requires_transcendence=False,new_color_faces_not_discarded=True,actual_vector_flux_bindings_proved=False,actual_vector_telescope_proved=False,whole_W2_readout_proved=False,full_C174_proved=False,ann_all_proved=False)
p.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(pin(p)))
