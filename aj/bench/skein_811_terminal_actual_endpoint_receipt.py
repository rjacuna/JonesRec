"""Freeze actual terminal12 and optionally original C174 finite source endpoints."""
import pathlib,json,hashlib,re,sys
from skein_811_terminal_alias_receipts import pin,checked,R,O

def closure(ms):
 seen=set();pending=list(ms);rows=[]
 while pending:
  m=pending.pop()
  if m in seen:continue
  seen.add(m);p=R/'lean'/pathlib.Path(m.replace('.','/')+'.lean')
  if not p.exists():continue
  rows.append(dict(source=pin(p),olean=pin(R/'lean/.lake/build/lib/lean'/pathlib.Path(m.replace('.','/')+'.olean'))))
  pending.extend(re.findall(r'^import +(JonesRec\.[A-Za-z0-9_.]+)',p.read_text(),re.M))
 return sorted(rows,key=lambda x:x['source']['path'])
def main():
 color='--color' in sys.argv;ms=['K811PhysicalTerminalActual12']+(['K811PhysicalColorRowActual174']if color else[]);rows=[checked(m,f'/tmp/{m}.log')for m in ms]
 names=['skein_811_terminal_first_batch_lean_receipt.json','skein_811_terminal_first_inputs_lean_receipt.json','skein_811_terminal_canonical_fractions_lean_receipt.json','skein_811_terminal_oldflux00_05_lean_receipt.json','skein_811_terminal_oldflux06_packed_resume_lean_receipt.json','skein_811_terminal_oldflux07_11_lean_receipt.json','skein_811_terminal_quotient_all12_lean_receipt.json','skein_811_terminal_sparse_batch_lean_receipt.json','skein_811_terminal_actual_contractions_lean_receipt.json','skein_811_terminal_balances_lean_receipt.json','skein_811_original_F_flat_actual_lean_receipt.json','skein_811_actual_interior44_lean_receipt.json'];p=O/('skein_811_actual_color_row174_lean_receipt.json'if color else'skein_811_actual_terminal12_lean_receipt.json');d=dict(schema='811.actual.terminal.color.source.endpoint.kernel.receipt.v1',modules=rows,prerequisite_receipts=[pin(O/n)for n in names],import_closure=closure(['JonesRec.Skein.'+m for m in ms]),producer=pin(R/'aj/bench/skein_811_terminal_assembly.py'),receipt_auditor=pin(pathlib.Path(__file__)),kernel_passed=True,standard_axioms_only=True,all36_signed_source_role_aliases_checked=True,canonical_upper12_operand_bound=True,actual_terminal12_proved=True,actual_original_color_row174_slot0_proved=color,full_C174_operator_transport_proved=False,ann_all_proved=False,no_ann_or_source_zero_premise=True,all_nat_original_guards_preserved=True);p.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(pin(p)));print(json.dumps(dict(import_modules=len(d['import_closure']))))
if __name__=='__main__':main()
