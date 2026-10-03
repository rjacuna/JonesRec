"""Bind upper leaf guards to independently proved actual natural-lattice domains."""
import json
from fractions import Fraction
from pathlib import Path
from skein_811_lower_coefficients import one,variables,plus,times,power,scale
ROOT=Path(__file__).resolve().parents[2]
def main():
 d=json.loads((ROOT/'out/qholo/skein_811_upper_all12_denominator_diagnostic.json').read_text());V,N,Z=[variables[x] for x in ['v','N','Z']];map=[]
 def add(poly,proof):
  map.append((poly,proof));map.append((scale(poly,-1),'neg_ne_zero.mpr ('+proof+')'))
 for i,p in enumerate([N,V,plus(times(power(V,2),N),scale(one,-1)),plus(times(power(V,2),N),one),plus(times(times(power(V,4),power(N,2)),Z),scale(one,-1)),plus(scale(Z,2),scale(one,-1)),plus(times(power(V,3),power(N,2)),scale(one,-1)),plus(times(power(V,3),power(N,2)),one),plus(plus(one,scale(power(V,2),-1)),times(power(V,4),power(N,2))),plus(plus(plus(one,scale(power(N,2),-1)),scale(times(power(V,2),power(N,2)),-1)),times(power(V,4),power(N,4))),plus(times(power(V,4),power(N,2)),scale(one,-2)),plus(times(V,N),scale(one,-1)),plus(times(V,N),one)]):
  add(p,f'hl.f{i}')
 for a,b,c in [(1,0,0),(2,2,0)]:
  p=times(times(power(V,a),power(N,b)),power(Z,c))
  for q in [-1,1]:add(plus(p,scale(one,q)),f'(Holonomic.ThirdSourceGuard811.monomial_add_ne v hv {a} {b} {c} (by decide) ({q}) n (2*k3))')
 add(plus(times(power(V,2),power(N,2)),scale(Z,-1)),'(Holonomic.RankFourPrimitiveBinding811.lower_pole_ne v n k3 hk)')
 lines=['import JonesRec.Skein.K811PhysicalColorUpperSharedFractions','import JonesRec.Skein.K811PhysicalColorLowerDomain','import JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811','namespace JonesRec.Skein.K811PhysicalColorUpperDomain','open K811PhysicalColorUpperSharedFractions','set_option maxHeartbeats 0','set_option maxRecDepth 100000','noncomputable section','variable {K : Type*} [Field K] [Algebra ℚ K]','theorem upper_regular_at (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v) (n k3 : ℕ) (hk : k3≤n) : UpperRegular v (v^n) (v^(2*k3)) := by','  have hl := K811PhysicalColorLowerDomain.lower_regular_at v hv n k3','  constructor']
 for i,ts in enumerate(d['factors']):
  f={tuple(e):Fraction(int(n),int(q)) for e,n,q in ts};hits=[proof for p,proof in map if p==f]
  if not hits:raise ValueError(('unbound actual upper denominator factor',i,ts))
  lines += [f'  · have hh := {hits[0]}',f'    convert hh using 1 <;> simp only [factor{i},Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,← pow_mul,Nat.mul_comm] <;> ring']
 lines+=['#print axioms upper_regular_at','end','end JonesRec.Skein.K811PhysicalColorUpperDomain'];p=ROOT/'lean/JonesRec/Skein/K811PhysicalColorUpperDomain.lean';p.write_text('\n'.join(lines)+'\n');print(p)
if __name__=='__main__':main()
