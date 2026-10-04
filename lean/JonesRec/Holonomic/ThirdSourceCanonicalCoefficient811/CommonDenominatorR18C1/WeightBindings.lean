import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C1.Fractions
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.Weight1Binding
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.Weight3Binding
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C1.WeightBindings
open Fractions ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000

theorem fraction_weight11 (v N Z Y : K) (hv : v≠0) (hN : N≠0) (hY : Y≠0)
    (hq : v^2-1≠0) (hs : v^2*Y-1≠0) (hm : v^4*N^2*Y-1≠0) :
    c v N Z Y 2/d v N Z Y 2 = coreWeight 1 v N Y Z 1 1 := by
  change CommonDenominatorR17C1.Fractions.c v N Z Y 2 / CommonDenominatorR17C1.Fractions.d v N Z Y 2 = _
  exact CommonDenominatorR17C1.Weight1Binding.fraction_binding v N Z Y hv hN hY hq hs hm

theorem fraction_weight31 (v N Z Y : K) (hv : v≠0) (hN : N≠0) (hY : Y≠0)
    (hq : v^2-1≠0) (hs : v^2*Y-1≠0) (hm : v^4*N^2*Y-1≠0) :
    c v N Z Y 3/d v N Z Y 3 = coreWeight 1 v N Y Z 3 1 := by
  change CommonDenominatorR17C1.Fractions.c v N Z Y 3 / CommonDenominatorR17C1.Fractions.d v N Z Y 3 = _
  exact CommonDenominatorR17C1.Weight3Binding.fraction_binding v N Z Y hv hN hY hq hs hm
#print axioms fraction_weight11
#print axioms fraction_weight31
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C1.WeightBindings
