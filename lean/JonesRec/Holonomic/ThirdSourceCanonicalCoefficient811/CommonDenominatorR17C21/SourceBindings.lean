import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C21.SourceBindings
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C21.Fractions
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C21.SourceBindings
open Fractions
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
theorem fraction_linear21 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 0/d v N Z Y 0=ThirdSourceTensorCanonicalBinding811.coreWeight 0 v N Y Z 21 21 := by
  exact CommonDenominatorR18C21.SourceBindings.fraction_linear21 v N Y Z ho hm hY
#print axioms fraction_linear21
theorem fraction_weight921 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0)
    (hc1 : v^2*N^2-1≠0) (hc2 : v^4*N^2-1≠0) :
    c v N Z Y 1/d v N Z Y 1=ThirdSourceTensorCanonicalBinding811.coreWeight 1 v N Y Z 9 21 := by
  exact CommonDenominatorR18C21.SourceBindings.fraction_weight921 v N Y Z ho hm hY hc1 hc2
#print axioms fraction_weight921
theorem fraction_weight2121 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 2/d v N Z Y 2=ThirdSourceTensorCanonicalBinding811.coreWeight 1 v N Y Z 21 21 := by
  exact CommonDenominatorR18C21.SourceBindings.fraction_weight2121 v N Y Z ho hm hY
#print axioms fraction_weight2121
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C21.SourceBindings
