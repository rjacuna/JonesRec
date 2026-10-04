"""Check remaining source coefficient aliases one module at a time through the shared guard."""
import pathlib,subprocess,json,hashlib,re
R=pathlib.Path(__file__).resolve().parents[2]
def pin(p):p=pathlib.Path(p);b=p.read_bytes();return dict(path=str(p.relative_to(R)) if p.is_relative_to(R) else str(p),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))
def main():
 rows=[]
 for rep in [0,4,6,8,10,12,14,18,22,26,30,34,38,40,42]:
  m=f'K811PhysicalLocal{rep:02d}RemainingAliases';s=R/f'lean/JonesRec/Skein/{m}.lean';o=R/f'lean/.lake/build/lib/lean/JonesRec/Skein/{m}.olean';log=pathlib.Path(f'/tmp/skein_811_local{rep:02d}_remaining_aliases.log');before=pin(s)
  print(json.dumps(dict(start_module=m)),flush=True)
  with log.open('w') as out:rc=subprocess.run(['python3',str(R/'aj/memory_guard.py'),'--cwd',str(R/'lean'),'--','lake','env','lean','-o',str(o),str(s)],stdout=out,stderr=subprocess.STDOUT).returncode
  if rc:raise SystemExit(rc)
  text=log.read_text();assert not any(x in text for x in ['error:','sorryAx','ofReduceBool']);assert before==pin(s);g=pathlib.Path(re.search(r'status (.+\.status\.json)',text)[1]);assert json.loads(g.read_text())['state']=='finished'
  rows.append(dict(module=m,source=before,olean=pin(o),log=pin(log),guard_status=pin(g),exit_code=rc));print(json.dumps(dict(checked_module=m,axiom_reports=text.count('depends on axioms'))),flush=True)
 p=R/'out/qholo/skein_811_local_remaining_aliases_batch_lean_receipt.json';p.write_text(json.dumps(dict(schema='811.actual.remaining.local.leaves.kernel.receipt.v1',modules=rows,producer=pin(R/'aj/bench/skein_811_local_remaining_aliases.py'),kernel_passed=True,standard_axioms_only=True,original_nested_denominators_retained=True,full_interior44_assembled=False,ann_all_proved=False),indent=2)+'\n');print(json.dumps(pin(p)),flush=True)
if __name__=='__main__':main()
