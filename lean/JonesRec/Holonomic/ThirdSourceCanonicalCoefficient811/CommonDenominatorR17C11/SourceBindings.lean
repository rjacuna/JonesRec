import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C11.Fractions
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C11.SourceBindings
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C11.SourceBindings
open Fractions ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
theorem selected36 (v N Z Y : K) : c v N Z Y 0/d v N Z Y 0 = coreSelected v N Y 36 11 := by
  exact CommonDenominatorR18C11.SourceBindings.fraction_selected36 v N Z Y
#print axioms selected36
theorem selected54 (v N Z Y : K) : c v N Z Y 1/d v N Z Y 1 = coreSelected v N Y 54 11 := by
  exact CommonDenominatorR18C11.SourceBindings.fraction_selected54 v N Z Y
#print axioms selected54
theorem weight111 (v N Z Y : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 2/d v N Z Y 2=coreWeight 1 v N Y Z 1 11 := by
  exact CommonDenominatorR18C11.SourceBindings.fraction_weight111 v N Z Y ho hm hY
#print axioms weight111
theorem weight1111 (v N Z Y : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 3/d v N Z Y 3=coreWeight 1 v N Y Z 11 11 := by
  exact CommonDenominatorR18C11.SourceBindings.fraction_weight1111 v N Z Y ho hm hY
#print axioms weight1111
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C11.SourceBindings
