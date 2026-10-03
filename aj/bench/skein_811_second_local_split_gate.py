"""Bounded sequential four-module gate; must run through memory_guard."""
import argparse,hashlib,json,subprocess,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
def pin(p):
 b=p.read_bytes();return dict(path=str(p.relative_to(ROOT)),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))
def main():
 ap=argparse.ArgumentParser();ap.add_argument('coordinate',type=int);a=ap.parse_args();rows=[]
 parts=sorted((ROOT/'lean/JonesRec/Skein').glob(f'K811PhysicalSecondLocal{a.coordinate:02d}PolynomialPart*811.lean'))
 if not parts:raise ValueError('missing split proofs')
 for stage in ['Data']+[p.stem.removeprefix(f'K811PhysicalSecondLocal{a.coordinate:02d}').removesuffix('811') for p in parts]+['Polynomial','Guards','Assembly']:
  name=f'K811PhysicalSecondLocal{a.coordinate:02d}{stage}811';source=ROOT/f'lean/JonesRec/Skein/{name}.lean';output=ROOT/f'lean/.lake/build/lib/lean/JonesRec/Skein/{name}.olean';before=pin(source);t=time.monotonic();print('BEGIN',stage,flush=True)
  c=subprocess.run(['lake','env','lean','-o',str(output.relative_to(ROOT/'lean')),str(source.relative_to(ROOT/'lean'))],cwd=ROOT/'lean',capture_output=True,text=True);print(c.stdout,c.stderr,flush=True)
  if c.returncode or 'sorryAx' in c.stdout+c.stderr:raise RuntimeError(f'{stage} kernel gate failed')
  if pin(source)!=before:raise ValueError('live source mutation')
  rows.append(dict(source=before,olean=pin(output),elapsed_seconds=round(time.monotonic()-t,3),kernel_passed=True,standard_axioms_only=True));print('END',stage,rows[-1]['elapsed_seconds'],flush=True)
 path=ROOT/f'out/qholo/skein_811_second_local{a.coordinate:02d}_lean_receipt.json'
 if path.exists():raise FileExistsError(path)
 path.write_text(json.dumps(dict(schema='811.second.local.split.cancelled.dag.kernel.receipt.v1',modules=rows,actual_local_source_binding_proved=False,original_guard_domain_retained=True,ann_all_proved=False),indent=2)+'\n')
if __name__=='__main__':main()
