"""Replay all24 diagonal primitive weights and upper faces against the portable bank."""
import hashlib,json,time
from pathlib import Path
from sage.all import QQ,PolynomialRing
ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'

def main():
 start=time.perf_counter(); path=OUT/'actual_integrated_second_two_primitive.json'
 artifact=json.loads(path.read_text()); P=PolynomialRing(QQ,names=('v','N','Z')); K=P.fraction_field()
 v,N,Z=P.gens(); R=PolynomialRing(K,'Y'); Y=R.gen()
 channels=[10,11,14,15,30,31,34,35,38,39,42,43]
 def scalar(rec):
  return K(P({tuple(e):QQ(c) for e,c in rec['numerator']}))/P({tuple(e):QQ(c) for e,c in rec['denominator']})
 def pair(rec):return tuple(R([scalar(c) for c in rec[k]]) for k in ['numerator','denominator'])
 rows={(r['kind'],r['row'],r['col']):r for r in artifact['records']}
 found=mutations=0
 for kind in range(2):
  phi=Y-v**2*N**2 if kind==0 else 1/Y-1/(v**2*N**2)
  A=(v**2*N**2-Y)**2*(v**4*N**2*Y-1)
  prod=A/(N**2*(v**2*Y-1)**2) if kind==0 else -A/(v**4*N**4*Y*(v**2*Y-1)**2)
  expected=prod-phi
  upper=N**2*(v**2-1)**2*(v**2*N**2+1)/(v**2*N**2-1) if kind==0 else -(v**2-1)**2*(v**2*N**2+1)/(v**4*N**2*(v**2*N**2-1))
  en,ed=R(expected.numerator()),R(expected.denominator())
  for row in channels:
   selected=[r for r in artifact['records'] if r['kind']==kind and r['row']==row]
   assert len(selected)==1 and selected[0]['col']==row
   rec=rows[kind,row,row]; wn,wd=pair(rec['weight'])
   assert wn*ed==wd*en and (wn+wd)*ed!=wd*en
   assert scalar(rec['upper'])==upper and scalar(rec['upper'])+1!=upper
   found+=1; mutations+=2
 report=dict(status='exact_diagonal_source_alias_readback',coordinates=found,mutations_rejected=mutations,
  channels=channels,artifact_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
  lean_sha256={name:hashlib.sha256((ROOT/'lean/JonesRec/Holonomic'/name).read_bytes()).hexdigest()
   for name in ['SecondSourceTwoPrimitiveChild811.lean','SecondSourceTwoPrimitiveDiagonal811.lean']},
  kernel_checked=False,seconds=time.perf_counter()-start)
 (OUT/'actual_integrated_second_two_primitive_diagonal_readback.json').write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps(report),flush=True)
if __name__=='__main__': main()
