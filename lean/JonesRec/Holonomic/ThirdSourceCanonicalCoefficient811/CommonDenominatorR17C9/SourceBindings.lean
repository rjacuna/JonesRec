import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C9.Fractions
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C9.SourceBindings
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C9.SourceBindings
open Fractions ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
theorem selected34 (v N Z Y : K) : c v N Z Y 0/d v N Z Y 0 = coreSelected v N Y 34 9 := by
  exact CommonDenominatorR18C9.SourceBindings.fraction_selected34 v N Z Y
#print axioms selected34
theorem selected52 (v N Z Y : K) : c v N Z Y 1/d v N Z Y 1 = coreSelected v N Y 52 9 := by
  exact CommonDenominatorR18C9.SourceBindings.fraction_selected52 v N Z Y
#print axioms selected52
theorem weight19 (v N Z Y : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    c v N Z Y 2/d v N Z Y 2 = coreWeight 1 v N Y Z 1 9 := by
  exact CommonDenominatorR18C9.SourceBindings.fraction_weight19 v N Z Y ho hm hY
#print axioms weight19
theorem weight99 (v N Z Y : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    c v N Z Y 3/d v N Z Y 3 = coreWeight 1 v N Y Z 9 9 := by
  exact CommonDenominatorR18C9.SourceBindings.fraction_weight99 v N Z Y ho hm hY
#print axioms weight99
theorem weight119 (v N Z Y : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    c v N Z Y 4/d v N Z Y 4 = coreWeight 1 v N Y Z 11 9 := by
  exact CommonDenominatorR18C9.SourceBindings.fraction_weight119 v N Z Y ho hm hY
#print axioms weight119
theorem weight139 (v N Z Y : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    c v N Z Y 5/d v N Z Y 5 = coreWeight 1 v N Y Z 13 9 := by
  exact CommonDenominatorR18C9.SourceBindings.fraction_weight139 v N Z Y ho hm hY
#print axioms weight139
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C9.SourceBindings
