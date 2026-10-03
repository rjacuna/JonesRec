import JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.Data

namespace JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.Guards
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Data
theorem actual_regular (v : K) [Algebra ℚ K] (hv : Transcendental ℚ v) (n k2 k3 : ℕ) :
    Regular v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  have hp := ThirdSourceGuard811.projection_regular_at v hv n k3
  have hm := ThirdSourceGuard811.monomial_add_ne v hv 4 2 2 (by decide) (-1) n k3
  have hY : (v^k2)^2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp.v_ne)
  refine ⟨?_⟩
  intro i; fin_cases i
  · simpa [atom,atom0,atom0part0,sub_eq_add_neg,add_comm,pow_mul,Nat.mul_comm] using hY
  · simpa [atom,atom1,atom1part0,sub_eq_add_neg,add_comm,pow_mul,Nat.mul_comm] using hp.N_ne
  · simpa [atom,atom2,atom2part0,sub_eq_add_neg,add_comm,pow_mul,Nat.mul_comm] using hp.v_ne
  · simpa [atom,atom3,atom3part0,sub_eq_add_neg,add_comm,pow_mul,Nat.mul_comm] using hp.color2Minus
  · simpa [atom,atom4,atom4part0,sub_eq_add_neg,add_comm,pow_mul,Nat.mul_comm] using hp.color2Plus
  · simpa [atom,atom5,atom5part0,sub_eq_add_neg,add_comm,pow_mul,Nat.mul_comm] using hm
  · simpa [atom,atom6,atom6part0,sub_eq_add_neg,add_comm,pow_mul,Nat.mul_comm] using hp.frame
  · simpa [atom,atom7,atom7part0,sub_eq_add_neg,add_comm,pow_mul,Nat.mul_comm] using hp.colorMinus
  · simpa [atom,atom8,atom8part0,sub_eq_add_neg,add_comm,pow_mul,Nat.mul_comm] using hp.colorPlus
  · simpa [atom,atom9,atom9part0,sub_eq_add_neg,add_comm,pow_mul,Nat.mul_comm] using hp.oddMinus
  · simpa [atom,atom10,atom10part0,sub_eq_add_neg,add_comm,pow_mul,Nat.mul_comm] using hp.oddPlus
#print axioms actual_regular
end
end JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.Guards
