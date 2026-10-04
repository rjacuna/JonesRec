import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C5.Fractions
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C5.TopBindings
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C5.WeightBindings
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C5.SourceBindings
open Fractions ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
theorem fraction_weight055 (v N Z Y : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 0/d v N Z Y 0 = coreWeight 0 v N Y Z 5 5 := by
  exact CommonDenominatorR18C5.TopBindings.fraction_weight055 v N Z Y ho hm hY
#print axioms fraction_weight055
theorem fraction_weight15 (v N Z Y : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 1/d v N Z Y 1 = coreWeight 1 v N Y Z 1 5 := by
  exact CommonDenominatorR18C5.WeightBindings.fraction_weight15 v N Z Y ho hm hY
#print axioms fraction_weight15
theorem fraction_weight35 (v N Z Y : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 2/d v N Z Y 2 = coreWeight 1 v N Y Z 3 5 := by
  exact CommonDenominatorR18C5.WeightBindings.fraction_weight35 v N Z Y ho hm hY
#print axioms fraction_weight35
theorem fraction_weight155 (v N Z Y : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 3/d v N Z Y 3 = coreWeight 1 v N Y Z 5 5 := by
  exact CommonDenominatorR18C5.TopBindings.fraction_weight155 v N Z Y ho hm hY
#print axioms fraction_weight155
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C5.SourceBindings
