import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C3.Fractions
import JonesRec.Holonomic.ThirdSourceTensorUnitNormalForm811
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C3.TargetBinding
open Fractions ThirdSourceIndex811 ThirdSourceTensorNodeAffine811 ThirdSourceTensorUnitNormalForm811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

theorem negative_target (v N Z Y : K) (h : Regular v N 1 Z) :
    (a v N Z Y 4 / b v N Z Y 4)*(c v N Z Y 4 / d v N Z Y 4) = -b0 v N Z := by
  rw [b0_fraction v N Z h]
  dsimp [a,b,c,d,Recon.PolynomialCircuit.eval]
  simp only [Int.cast_one,div_one,mul_one]
  rw [← neg_div]
  congr 1 <;> ring!
#print axioms negative_target
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C3.TargetBinding
