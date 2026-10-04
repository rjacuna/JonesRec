import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C3.Fractions
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C3.SelectedBindings
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C3.WeightBindings
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C3.SourceBindings
open Fractions ThirdSourceTensorSelectedBinding811 ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem selected30 (v N Z Y : K) : c v N Z Y 0/d v N Z Y 0 = coreSelected v N Y 30 3 := by
  exact CommonDenominatorR18C3.SelectedBindings.selected30 v N Z Y

theorem selected46 (v N Z Y : K) : c v N Z Y 1/d v N Z Y 1 = coreSelected v N Y 46 3 := by
  exact CommonDenominatorR18C3.SelectedBindings.selected46 v N Z Y

theorem weight13 (v N Z Y : K) (hv : v ≠ 0) (hN : N ≠ 0) (hY : Y ≠ 0)
    (hq : v^2-1 ≠ 0) (hs : v^2*Y-1 ≠ 0) (hm : v^4*N^2*Y-1 ≠ 0) :
    c v N Z Y 2/d v N Z Y 2 = coreWeight 1 v N Y Z 1 3 := by
  exact CommonDenominatorR18C3.WeightBindings.fraction_weight13 v N Z Y hv hN hY hq hs hm

theorem weight33 (v N Z Y : K) (hv : v ≠ 0) (hN : N ≠ 0) (hY : Y ≠ 0)
    (hq : v^2-1 ≠ 0) (hs : v^2*Y-1 ≠ 0) (hm : v^4*N^2*Y-1 ≠ 0) :
    c v N Z Y 3/d v N Z Y 3 = coreWeight 1 v N Y Z 3 3 := by
  exact CommonDenominatorR18C3.WeightBindings.fraction_weight33 v N Z Y hv hN hY hq hs hm
#print axioms selected30
#print axioms selected46
#print axioms weight13
#print axioms weight33
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C3.SourceBindings
