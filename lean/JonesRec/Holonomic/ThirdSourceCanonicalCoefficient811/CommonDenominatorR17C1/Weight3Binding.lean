import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.Fractions
import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.Weight3Binding
open ThirdSourceTensorCanonicalBinding811 Fractions
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem actual_weight31 (v N Y Z : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hY : Y ≠ 0) (hq : v^2-1 ≠ 0) (hs : v^2*Y-1 ≠ 0)
    (hm : v^4*N^2*Y-1 ≠ 0) :
    coreWeight 1 v N Y Z 3 1 = (v^2*N^2-Y)/(N^2*(v^2*Y-1)) := by
  change (-Y*(v^2-1)^4/(v^2*(v^2*Y-1)^2*(v^4*N^2*Y-1))) *
    (-v^3*(v^2*Y-1)/(v^2-1)^2) *
    ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2)) - 0 = _
  rw [sub_zero]
  simp only [div_mul_div_comm]
  apply (div_eq_div_iff ?_ ?_).2
  · ring
  all_goals repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact hv | exact hN | exact hY | exact hq | exact hs | exact hm

theorem fraction_binding (v N Z Y : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hY : Y ≠ 0) (hq : v^2-1 ≠ 0) (hs : v^2*Y-1 ≠ 0)
    (hm : v^4*N^2*Y-1 ≠ 0) :
    c v N Z Y 3 / d v N Z Y 3 = coreWeight 1 v N Y Z 3 1 := by
  rw [actual_weight31 v N Y Z hv hN hY hq hs hm]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring!
#print axioms actual_weight31
#print axioms fraction_binding
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.Weight3Binding
