import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.Fractions
import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.Weight1Binding
open ThirdSourceTensorCanonicalBinding811 Fractions FirstK2CoefficientRecipes811 SecondSourceTwoPrimitiveCanceled811
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def numerator (v N Y : K) : K :=
  -v^6*N^6-v^6*N^4*Y+v^4*N^4*Y+2*v^4*N^4+v^4*N^2*Y^2-3*v^2*N^2*Y+Y^2

theorem actual_weight11 (v N Y Z : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hY : Y ≠ 0) (hq : v^2-1 ≠ 0) (hs : v^2*Y-1 ≠ 0)
    (hm : v^4*N^2*Y-1 ≠ 0) :
    coreWeight 1 v N Y Z 1 1 = numerator v N Y/(v^2*N^4*(v^2*Y-1)^2) := by
  change (-numerator0 v N Y/(v^2*Y*N^2*reducedDenominator0 v N Y)) *
    ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2)) -
    (1/Y-1/(v^2*N^2)) = _
  unfold reducedDenominator0
  simp only [pow_zero,one_mul,mul_one]
  field_simp [hv,hN,hY,hq,hs,hm]
  unfold numerator0 numerator
  field_simp [hv,hN,hY,hq,hs,hm]
  ring

theorem fraction_binding (v N Z Y : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hY : Y ≠ 0) (hq : v^2-1 ≠ 0) (hs : v^2*Y-1 ≠ 0)
    (hm : v^4*N^2*Y-1 ≠ 0) :
    c v N Z Y 2 / d v N Z Y 2 = coreWeight 1 v N Y Z 1 1 := by
  rw [actual_weight11 v N Y Z hv hN hY hq hs hm]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  unfold numerator
  congr 1 <;> ring!
#print axioms actual_weight11
#print axioms fraction_binding
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.Weight1Binding
