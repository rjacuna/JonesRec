import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C13.Fractions
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C13.SourceBindings
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C13.SourceBindings
open Fractions ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
theorem selected38 (v N Z Y : K) : c v N Z Y 0/d v N Z Y 0 = coreSelected v N Y 38 13 := by
  exact CommonDenominatorR18C13.SourceBindings.fraction_selected38 v N Z Y
#print axioms selected38
theorem selected56 (v N Z Y : K) : c v N Z Y 1/d v N Z Y 1 = coreSelected v N Y 56 13 := by
  exact CommonDenominatorR18C13.SourceBindings.fraction_selected56 v N Z Y
#print axioms selected56
theorem weight113 (v N Z Y : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    c v N Z Y 2/d v N Z Y 2 = coreWeight 1 v N Y Z 1 13 := by
  exact CommonDenominatorR18C13.SourceBindings.fraction_weight113 v N Z Y ho hm hY
#print axioms weight113
theorem weight913 (v N Z Y : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    c v N Z Y 3/d v N Z Y 3 = coreWeight 1 v N Y Z 9 13 := by
  exact CommonDenominatorR18C13.SourceBindings.fraction_weight913 v N Z Y ho hm hY
#print axioms weight913
theorem weight1313 (v N Z Y : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    c v N Z Y 4/d v N Z Y 4 = coreWeight 1 v N Y Z 13 13 := by
  exact CommonDenominatorR18C13.SourceBindings.fraction_weight1313 v N Z Y ho hm hY
#print axioms weight1313
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C13.SourceBindings
