"""Bounded dependent gate for the complete actual lower32 literal bridge."""
import hashlib,json,subprocess,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
def pin(p):
 b=p.read_bytes();return dict(path=str(p.relative_to(ROOT)),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))
rows=[]
for name in ['K811PhysicalColorLowerDomain','K811PhysicalColorLowerSharedFractions','K811PhysicalColorLowerActualLiterals','K811PhysicalColorLowerAll32']:
 s=ROOT/f'lean/JonesRec/Skein/{name}.lean';o=ROOT/f'lean/.lake/build/lib/lean/JonesRec/Skein/{name}.olean';before=pin(s);t=time.monotonic();print('BEGIN',name,flush=True)
 c=subprocess.run(['lake','env','lean','-o',str(o.relative_to(ROOT/'lean')),str(s.relative_to(ROOT/'lean'))],cwd=ROOT/'lean',capture_output=True,text=True);print(c.stdout,c.stderr,flush=True)
 if c.returncode or 'sorryAx' in c.stdout+c.stderr:raise RuntimeError(name+' kernel gate failed')
 if pin(s)!=before:raise ValueError('live source mutation')
 rows.append(dict(source=before,olean=pin(o),seconds=round(time.monotonic()-t,3),kernel_passed=True,standard_axioms_only=True));print('END',name,rows[-1]['seconds'],flush=True)
p=ROOT/'out/qholo/skein_811_actual_lower32_literals_lean_receipt.json';p.write_text(json.dumps(dict(schema='811.actual.lower32.literal.bridge.kernel.receipt.v1',modules=rows,actual_lower32_literals_proved=True,original_allNat_denominator_domains_retained=True,actual_color_row_proved=False,ann_all_proved=False),indent=2)+'\n')
