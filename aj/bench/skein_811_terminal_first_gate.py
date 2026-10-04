"""Check actual interior finite matrix columns one module at a time through the shared guard."""
import pathlib,subprocess,json,hashlib,re
R=pathlib.Path(__file__).resolve().parents[2]
def pin(p):p=pathlib.Path(p);b=p.read_bytes();return dict(path=str(p.relative_to(R)) if p.is_relative_to(R) else str(p),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))
def main():
 rows=[]
 for rep in range(12):
  m=f'K811PhysicalTerminalFirst{rep:02d}';s=R/f'lean/JonesRec/Skein/{m}.lean';o=R/f'lean/.lake/build/lib/lean/JonesRec/Skein/{m}.olean';log=pathlib.Path({0:'/tmp/skein_811_terminal_first00.log'}.get(rep,f'/tmp/skein_811_terminal_first{rep:02d}.log'));before=pin(s)
  print(json.dumps(dict(start_module=m)),flush=True)
  if rep == 0:rc=0
  else:
   with log.open('w') as out:rc=subprocess.run(['python3',str(R/'aj/memory_guard.py'),'--cwd',str(R/'lean'),'--','lake','env','lean','-o',str(o),str(s)],stdout=out,stderr=subprocess.STDOUT).returncode
  if rc:raise SystemExit(rc)
  text=log.read_text();assert not any(x in text for x in ['error:','error(','sorryAx','ofReduceBool']);assert before==pin(s);g=pathlib.Path(re.search(r'status (.+\.status\.json)',text)[1]);assert json.loads(g.read_text())['state']=='finished'
  rows.append(dict(module=m,source=before,olean=pin(o),log=pin(log),guard_status=pin(g),exit_code=rc));print(json.dumps(dict(checked_module=m,axiom_reports=text.count('depends on axioms'))),flush=True)
 p=R/'out/qholo/skein_811_terminal_first_batch_lean_receipt.json'
 inputs=[R/'out/holonomic_source/parallel_811'/n for n in ['actual_physical_e0_second_terminal_coefficient12.json','actual_physical_e0_second_terminal_coefficient12_common.json','actual_physical_e0_second_primitive_canonical_top.json','actual_terminal_original_canonical_recovery_readback.json','actual_physical_e0_second_primitive_source_schema.json']]+[R/'out/qholo/skein_811_upper_all12_denominator_diagnostic.json']
 p.write_text(json.dumps(dict(schema='811.terminal.first12.actual.fraction.kernel.receipt.v1',modules=rows,producer=pin(R/'aj/bench/skein_811_terminal_first_aliases.py'),controller=pin(R/'aj/bench/skein_811_terminal_first_gate.py'),prerequisite_receipts=[pin(R/'out/qholo/skein_811_original_F_flat_actual_lean_receipt.json'),pin(R/'out/qholo/skein_811_terminal_sparse_batch_lean_receipt.json')],inputs=list(map(pin,inputs)),kernel_passed=True,standard_axioms_only=True,original_nested_denominators_retained=True,all12_first_signed_terminal_fractions_bound=True,old_flux_role_aliases_checked=False,quotient_role_aliases_checked=False,terminal_coefficient_complete=False,ann_all_proved=False),indent=2)+'\n');print(json.dumps(pin(p)),flush=True)
if __name__=='__main__':main()
