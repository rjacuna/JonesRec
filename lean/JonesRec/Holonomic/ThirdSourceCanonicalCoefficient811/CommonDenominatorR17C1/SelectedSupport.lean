import JonesRec.Holonomic.ThirdSourceTensorSelectedBinding811
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.SelectedSupport
open ThirdSourceTensorSelectedBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem column1_zero (v N Y : K) (r : Fin 65) (h6 : r ≠ 6) (h28 : r ≠ 28) (h44 : r ≠ 44) :
    coreSelected v N Y r 1 = 0 := by
  fin_cases r <;> first | exact False.elim (h6 rfl) | exact False.elim (h28 rfl) | exact False.elim (h44 rfl) | rfl
#print axioms column1_zero
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.SelectedSupport
