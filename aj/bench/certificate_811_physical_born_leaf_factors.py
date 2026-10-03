"""Exact original Born pilot leaf denominator factorizations; preserves all guards."""
import sys,json,hashlib,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
from sage.all import QQ,PolynomialRing

def main():
 start=time.perf_counter();P=PolynomialRing(QQ,names=('v','N','Y'));records=[]
 for kind in ['interior','lower','upper']:
  path=OUT/f'actual_physical_offset1_born_{kind}_dag_coordinate0.json';p=json.loads(path.read_text());leaves=[]
  for i,n in enumerate(p['nodes']):
   if n['op']!='rational_leaf':continue
   d=P({tuple(e):QQ(c) for e,c in n['denominator']});fac=d.factor();replay=P(fac.unit())
   fs=[]
   for f,k in fac:
    replay*=f**k;fs.append(dict(polynomial=[[list(e),str(c)] for e,c in f.dict().items()],power=int(k),display=str(f)))
   if replay!=d:raise ArithmeticError('factor replay failed')
   leaves.append(dict(node=i,unit=str(fac.unit()),factors=fs,original_denominator=n['denominator']))
  records.append(dict(path=str(path),sha256=hashlib.sha256(path.read_bytes()).hexdigest(),leaves=leaves))
 dest=OUT/'actual_physical_offset1_born_coordinate0_original_leaf_factors.json';dest.write_text(json.dumps(dict(packets=records,exact_factor_replay=True,original_domain_retained=True,kernel_checked=False,ann_all_proved=False),indent=2)+'\n');print(json.dumps(dict(path=str(dest),seconds=time.perf_counter()-start,factors=sorted({f['display'] for p in records for n in p['leaves'] for f in n['factors']}))),flush=True)
if __name__=='__main__':main()
