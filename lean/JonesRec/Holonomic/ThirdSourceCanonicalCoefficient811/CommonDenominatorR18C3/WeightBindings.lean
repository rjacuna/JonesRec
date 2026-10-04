import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C3.Fractions
import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811

namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C3.WeightBindings
open ThirdSourceTensorCanonicalBinding811 Fractions FirstK2CoefficientRecipes811
open SecondSourceTwoPrimitiveCanceled811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem actual_weight13 (v N Y Z : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hY : Y ≠ 0) (hq : v^2-1 ≠ 0) (hs : v^2*Y-1 ≠ 0)
    (hm : v^4*N^2*Y-1 ≠ 0) :
    coreWeight 1 v N Y Z 1 3 = (v^2*N^2-Y)^2/(v^6*N^6*(v^2*Y-1)^2) := by
  change (-numerator1 v N Y/(v^2*Y*N^2*reducedDenominator1 v N Y)) *
    ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2)) - 0 = _
  rw [sub_zero]
  unfold reducedDenominator1
  simp only [pow_zero,one_mul,mul_one]
  field_simp [hv,hN,hY,hq,hs,hm]
  unfold numerator1
  field_simp [hv,hN,hY,hq,hs,hm]
  ring_nf at hq hs hm ⊢
  field_simp [hv,hN,hY,hq,hs,hm]
  ring

theorem actual_weight33 (v N Y Z : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hY : Y ≠ 0) (hq : v^2-1 ≠ 0) (hs : v^2*Y-1 ≠ 0)
    (hm : v^4*N^2*Y-1 ≠ 0) :
    coreWeight 1 v N Y Z 3 3 =
      (1-v^4*N^2)*(v^2*N^2-Y)/(v^4*N^4*(v^2*Y-1)) := by
  change (-Y*(v^2-1)^4/(v^2*(v^2*Y-1)^2*(v^4*N^2*Y-1))) *
    (-v*(v^2*Y-1)*(v^2*Y-v^4*N^2)/(Y*(v^2-1)^2*(v^4*N^2))) *
    ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2)) -
    (1/Y-1/(v^2*N^2)) = _
  field_simp [hv,hN,hY,hq,hs,hm]
  have hp : 1-v^2*Y-v^4*N^2*Y+v^6*N^2*Y^2 ≠ 0 := by
    have he : 1-v^2*Y-v^4*N^2*Y+v^6*N^2*Y^2 = (v^2*Y-1)*(v^4*N^2*Y-1) := by ring
    rw [he]
    exact mul_ne_zero hs hm
  ring_nf at hq hs hm hp ⊢
  field_simp [hv,hN,hY,hq,hs,hm,hp]
  ring

theorem fraction_weight13 (v N Z Y : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hY : Y ≠ 0) (hq : v^2-1 ≠ 0) (hs : v^2*Y-1 ≠ 0)
    (hm : v^4*N^2*Y-1 ≠ 0) :
    c v N Z Y 2 / d v N Z Y 2 = coreWeight 1 v N Y Z 1 3 := by
  rw [actual_weight13 v N Y Z hv hN hY hq hs hm]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring!

theorem fraction_weight33 (v N Z Y : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hY : Y ≠ 0) (hq : v^2-1 ≠ 0) (hs : v^2*Y-1 ≠ 0)
    (hm : v^4*N^2*Y-1 ≠ 0) :
    c v N Z Y 3 / d v N Z Y 3 = coreWeight 1 v N Y Z 3 3 := by
  rw [actual_weight33 v N Y Z hv hN hY hq hs hm]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring!

#print axioms actual_weight13
#print axioms actual_weight33
#print axioms fraction_weight13
#print axioms fraction_weight33
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C3.WeightBindings
