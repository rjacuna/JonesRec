import JonesRec.Holonomic.ThirdSourceTensorPhi3Guard811

/-! Recovery of a missing odd unit moment is safe on the original strict
third-index domain. This nonvanishing proof needs no source-zero premise. -/
namespace JonesRec.Holonomic.ThirdSourceTensorUnitGuard811
open QSeries QSeries.RacahNewton ThirdSourceTensorNodeAffine811
open ThirdSourceTensorOriginalBinding811 ThirdSourceIndex811 ThirdSourceTensorPhi3Guard811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false

theorem b0_ne_at (v : K) [Ore.QGeneric v] (n k3 : ℕ) (hk : k3<n) :
    b0 v (v^n) ((v^k3)^2) ≠ 0 := by
  have h : Regular v (v^n) 1 ((v^k3)^2) := by simpa using regular_at v n 0 k3 hk
  have hs : v^2*(v^n)^2-(v^k3)^2 ≠ 0 := by
    rw [← pow_mul,← pow_mul,← pow_add]
    exact power_difference_ne v _ _ (by omega)
  unfold b0
  exact mul_ne_zero (mul_ne_zero (index_ne _ _ _ h) (actual_leaf_diagonal_ne v n 0 k3 hk))
    (div_ne_zero (neg_ne_zero.mpr hs)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.N_ne) h.x3_ne) h.v_ne)
        (pow_ne_zero _ h.quantum)) h.color3))

#print axioms b0_ne_at
end
end JonesRec.Holonomic.ThirdSourceTensorUnitGuard811
