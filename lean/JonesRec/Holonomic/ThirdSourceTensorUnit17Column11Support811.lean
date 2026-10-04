import JonesRec.Holonomic.ThirdSourceTensorUnit17Support811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit17Column11Support811
open ThirdSourceTensorUnit17Support811 ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem selected_tail (v N Y : K) (i : Fin 10) (h3 : i ≠ 3) (h8 : i ≠ 8) :
    coreSelected v N Y (selectedRows i) 11 = 0 := by
  fin_cases i <;> first | exact False.elim (h3 rfl) | exact False.elim (h8 rfl) | rfl

theorem linear_zero (v N Y Z : K) (i : Fin 6) :
    coreWeight 0 v N Y Z (linearRows i) 11 = 0 := by
  fin_cases i
  all_goals
    first | change (0:K)*_ - 0 = 0 | change (_*(0:K))*_ - 0 = 0
    simp

theorem zero_tail (v N Y Z : K) (i : Fin 11) (h0 : i ≠ 0) (h5 : i ≠ 5) :
    coreWeight 1 v N Y Z (zeroRows i) 11 = 0 := by
  fin_cases i
  all_goals
    first | exact False.elim (h0 rfl) | exact False.elim (h5 rfl) | change (0:K)*_ - 0 = 0 | change (_*(0:K))*_ - 0 = 0
  all_goals simp
#print axioms selected_tail
#print axioms linear_zero
#print axioms zero_tail
end
end JonesRec.Holonomic.ThirdSourceTensorUnit17Column11Support811
