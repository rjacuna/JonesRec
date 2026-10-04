import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C5.Fractions
import JonesRec.Holonomic.ThirdSourceTensorR2C5Actual811
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C5.TopBindings
open Fractions ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxRecDepth 100000

theorem fraction_weight055 (v N Z Y : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 0/d v N Z Y 0=coreWeight 0 v N Y Z 5 5 := by
  change ThirdSourceTensorR2C5Arithmetic811.right_numerator2 v N Y Z /
    ThirdSourceTensorR2C5Arithmetic811.right_denominator2 v N Y Z = _
  exact (ThirdSourceTensorR2C5Actual811.actual_weight055 v N Y Z hOuter hMoment hY).symm

theorem fraction_weight155 (v N Z Y : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 3/d v N Z Y 3=coreWeight 1 v N Y Z 5 5 := by
  change ThirdSourceTensorR2C5Arithmetic811.right_numerator4 v N Y Z /
    ThirdSourceTensorR2C5Arithmetic811.right_denominator4 v N Y Z = _
  exact (ThirdSourceTensorR2C5Actual811.actual_weight155 v N Y Z hOuter hMoment hY).symm
#print axioms fraction_weight055
#print axioms fraction_weight155
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C5.TopBindings
