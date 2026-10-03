"""Sequential bounded Lean gates. Run this program through memory_guard."""
import argparse,hashlib,json,subprocess,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
def pin(p):
 b=p.read_bytes();return dict(path=str(p.relative_to(ROOT)),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))
def main():
 a=argparse.ArgumentParser();a.add_argument('batch');a.add_argument('representatives',type=int,nargs='+');a=a.parse_args()
 if len(a.representatives)>6:raise ValueError('profile at most six representatives per lane admission')
 rows=[]
 for r in a.representatives:
  name=f'K811PhysicalOffset1Representative{r}';source=ROOT/f'lean/JonesRec/Skein/{name}.lean';o=ROOT/f'lean/.lake/build/lib/lean/JonesRec/Skein/{name}.olean';before=pin(source);t=time.monotonic()
  print('BEGIN',r,flush=True)
  c=subprocess.run(['lake','env','lean','-o',str(o.relative_to(ROOT/'lean')),str(source.relative_to(ROOT/'lean'))],cwd=ROOT/'lean',capture_output=True,text=True)
  print(c.stdout,c.stderr,flush=True)
  if c.returncode or 'sorryAx' in c.stdout+c.stderr:raise RuntimeError(f'kernel gate failed {r}')
  if before!=pin(source):raise RuntimeError('source drift during gate')
  rows.append(dict(representative=r,source=before,olean=pin(o),elapsed_seconds=round(time.monotonic()-t,3),kernel_passed=True,standard_axioms_only=True))
  print('END',r,rows[-1]['elapsed_seconds'],flush=True)
 path=ROOT/f'out/qholo/skein_811_offset1_scalar_{a.batch}_lean_receipt.json'
 if path.exists():raise FileExistsError(path)
 path.write_text(json.dumps(dict(schema='811.offset1.scalar.literal.kernel.batch.v1',modules=rows,actual_source_transport_proved=False,ann_all_proved=False),indent=2)+'\n')
if __name__=='__main__':main()
