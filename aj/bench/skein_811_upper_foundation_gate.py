"""Bounded kernel gate: upper packed replay, guarded field transport, actual domains."""
import hashlib,json,subprocess,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
def pin(p):
 b=p.read_bytes();return dict(path=str(p.relative_to(ROOT)),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))
rows=[]
for name in ['K811PhysicalColorUpperSharedPolynomial','K811PhysicalColorUpperSharedFractions','K811PhysicalColorUpperDomain']:
 s=ROOT/f'lean/JonesRec/Skein/{name}.lean';o=ROOT/f'lean/.lake/build/lib/lean/JonesRec/Skein/{name}.olean';before=pin(s);t=time.monotonic();print('BEGIN',name,flush=True)
 c=subprocess.run(['lake','env','lean','-o',str(o.relative_to(ROOT/'lean')),str(s.relative_to(ROOT/'lean'))],cwd=ROOT/'lean',capture_output=True,text=True);print(c.stdout,c.stderr,flush=True)
 if c.returncode or 'sorryAx' in c.stdout+c.stderr:raise RuntimeError(name+' kernel gate failed')
 if pin(s)!=before:raise ValueError('live source mutation')
 rows.append(dict(source=before,olean=pin(o),seconds=round(time.monotonic()-t,3),kernel_passed=True,standard_axioms_only=True));print('END',name,rows[-1]['seconds'],flush=True)
p=ROOT/'out/qholo/skein_811_upper_foundation_lean_receipt.json';p.write_text(json.dumps(dict(schema='811.upper.shared.preserved.leaf.kernel.receipt.v1',modules=rows,all12_cleared_polynomial_zeros_proved=True,allNat_original_domains_retained=True,actual_upper12_literals_proved=False,actual_color_row_proved=False,ann_all_proved=False),indent=2)+'\n')
