import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.Support
open ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-- Structural support of odd source rows in column1. The zero claims
hold over every field and do not come from a numerical specialization. -/
theorem odd_rows_zero (v N Y Z : K) (r : Fin 11) (h0 : r ≠ 0) (h1 : r ≠ 1) :
    coreWeight 1 v N Y Z (finProdFinEquiv (r,(1:Fin 2))) 1 = 0 := by
  fin_cases r
  · exact False.elim (h0 rfl)
  · exact False.elim (h1 rfl)
  all_goals
    first | change (0:K)*_ - 0 = 0 | change (_*(0:K))*_ - 0 = 0
    simp
#print axioms odd_rows_zero
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.Support
