"""Small common denominator factor certificate, original guards retained."""
import json,hashlib
from pathlib import Path
from sage.all import QQ,PolynomialRing
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
p=OUT/'actual_integrated_third_core_common_denominators_R2C4.json';x=json.loads(p.read_text());P=PolynomialRing(QQ,names=('v','N','Z','Y'));D=P({tuple(e):QQ(c) for e,c in x['rows'][0]['common_denominator']});f=D.factor();replay=P(f.unit());facts=[]
for a,k in f:
 replay*=a**k;facts.append(dict(polynomial=[[list(e),str(c)] for e,c in a.dict().items()],power=int(k),display=str(a)))
if replay!=D:raise ArithmeticError('factor replay')
r=dict(source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),unit=str(f.unit()),factors=facts,exact_factor_replay=True,original_guards_retained=True,kernel_checked=False,ann_all_proved=False)
(OUT/'actual_integrated_third_core_R2C4_common_factor.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r),flush=True)
