import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C7.Fractions
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C7.SourceBindings
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C7.SourceBindings
open Fractions ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
theorem fraction_weight077 (v N Z Y : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 0/d v N Z Y 0 = coreWeight 0 v N Y Z 7 7 := by
  exact CommonDenominatorR18C7.SourceBindings.fraction_weight077 v N Z Y ho hm hY
#print axioms fraction_weight077
theorem fraction_weight17 (v N Z Y : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 1/d v N Z Y 1 = coreWeight 1 v N Y Z 1 7 := by
  exact CommonDenominatorR18C7.SourceBindings.fraction_weight17 v N Z Y ho hm hY
#print axioms fraction_weight17
theorem fraction_weight37 (v N Z Y : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 2/d v N Z Y 2 = coreWeight 1 v N Y Z 3 7 := by
  exact CommonDenominatorR18C7.SourceBindings.fraction_weight37 v N Z Y ho hm hY
#print axioms fraction_weight37
theorem fraction_weight177 (v N Z Y : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 3/d v N Z Y 3 = coreWeight 1 v N Y Z 7 7 := by
  exact CommonDenominatorR18C7.SourceBindings.fraction_weight177 v N Z Y ho hm hY
#print axioms fraction_weight177
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C7.SourceBindings
