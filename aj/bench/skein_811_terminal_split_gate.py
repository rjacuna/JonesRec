"""Bounded module-by-module kernel gate for unchanged split product statements."""
import argparse,pathlib,json,subprocess,re,hashlib
R=pathlib.Path(__file__).resolve().parents[2]
def pin(p):b=p.read_bytes();return dict(path=str(p.relative_to(R)) if p.is_relative_to(R) else str(p),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))
def main():
 a=argparse.ArgumentParser();a.add_argument('manifest');x=a.parse_args();mp=R/x.manifest;d=json.loads(mp.read_text());checked=[]
 for row in [d['data']]+d['product_modules']+[d['assembly']]:
  s=R/row['path'];assert pin(s)==row;m=s.stem;o=R/f'lean/.lake/build/lib/lean/JonesRec/Skein/{m}.olean';log=pathlib.Path('/tmp/'+m+'_split.log');print(json.dumps(dict(start_module=m)),flush=True)
  with log.open('w') as f:rc=subprocess.run(['python3',str(R/'aj/memory_guard.py'),'--cwd',str(R/'lean'),'--','lake','env','lean','-o',str(o),str(s)],stdout=f,stderr=subprocess.STDOUT).returncode
  if rc:raise SystemExit(rc)
  t=log.read_text();assert not any(z in t for z in ['error:','error(','sorryAx','ofReduceBool']);g=pathlib.Path(re.search(r'status (.+\.status\.json)',t)[1]);assert json.loads(g.read_text())['state']=='finished';assert pin(s)==row;checked.append(dict(module=m,source=pin(s),olean=pin(o),log=pin(log),guard_status=pin(g),exit_code=rc,axiom_reports=t.count('depends on axioms')));print(json.dumps(dict(checked_module=m,axiom_reports=checked[-1]['axiom_reports'])),flush=True)
 p=mp.with_name(mp.stem.replace('_manifest','_lean_receipt')+'.json');p.write_text(json.dumps(dict(schema='811.terminal.split.local.kernel.receipt.v1',manifest=pin(mp),modules=checked,controller=pin(pathlib.Path(__file__).resolve()),kernel_passed=True,standard_axioms_only=True,terminal_coefficient_complete=False,ann_all_proved=False),indent=2)+'\n');print(json.dumps(pin(p)),flush=True)
if __name__=='__main__':main()
