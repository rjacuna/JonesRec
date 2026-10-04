import JonesRec.Holonomic.ThirdSourceTensorUnit17Support811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit17Column15Support811
open ThirdSourceTensorUnit17Support811 ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem selected_zero (v N Y : K) (i : Fin 10) :
    coreSelected v N Y (selectedRows i) 15 = 0 := by
  fin_cases i <;> rfl

theorem linear_tail (v N Y Z : K) (i : Fin 6) (h2 : i ≠ 2) :
    coreWeight 0 v N Y Z (linearRows i) 15 = 0 := by
  fin_cases i
  all_goals
    first | exact False.elim (h2 rfl) | change (0:K)*_ - 0 = 0 | change (_*(0:K))*_ - 0 = 0
  all_goals simp

theorem zero_tail (v N Y Z : K) (i : Fin 11)
    (h0 : i ≠ 0) (h4 : i ≠ 4) (h5 : i ≠ 5) (h6 : i ≠ 6) (h7 : i ≠ 7) :
    coreWeight 1 v N Y Z (zeroRows i) 15 = 0 := by
  fin_cases i
  all_goals
    first | exact False.elim (h0 rfl) | exact False.elim (h4 rfl) |
      exact False.elim (h5 rfl) | exact False.elim (h6 rfl) | exact False.elim (h7 rfl) |
      change (0:K)*_ - 0 = 0 | change (_*(0:K))*_ - 0 = 0
  all_goals simp
#print axioms selected_zero
#print axioms linear_tail
#print axioms zero_tail
end
end JonesRec.Holonomic.ThirdSourceTensorUnit17Column15Support811
