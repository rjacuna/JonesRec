import JonesRec.Holonomic.ThirdSourceTensorMomentRows174811

/-! The missing odd second moment can be recovered on the true strict third
range. Nonvanishing is proved from original index/leaf factors, independently
of any source zero relation. -/
namespace JonesRec.Holonomic.ThirdSourceTensorPhi3Guard811
open QSeries QSeries.RacahNewton
open ThirdSourceTensorNodeAffine811 ThirdSourceTensorOriginalBinding811 ThirdSourceIndex811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false

def B (v N Z : K) : K := b0 v N Z+v^2*b1 v N Z

theorem B_factor (v N Z : K) (h : Regular v N 1 Z) :
    B v N Z = indexFactor v N Z*leafFlat v N Z 1 1*
      ((v^2*N^2-Z)*(v^4*N^2-1)/(N^2*Z*v*(v^2-1)^2*(v^6*N^4-1))) := by
  unfold B b0 b1
  field_simp [h.N_ne,h.x3_ne,h.v_ne,h.quantum,h.color3] <;> ring

theorem index_ne (v N Z : K) (h : Regular v N 1 Z) : indexFactor v N Z ≠ 0 := by
  unfold indexFactor
  apply div_ne_zero
  · exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 h.N_ne))
      (pow_ne_zero 2 h.x3_ne)) (pow_ne_zero 4 h.quantum)
  · repeat' first | apply mul_ne_zero | apply pow_ne_zero |
      exact h.self | exact h.interior | exact h.mixed

theorem B_ne_at (v : K) [Ore.QGeneric v] (n k3 : ℕ) (hk : k3<n) :
    B v (v^n) ((v^k3)^2) ≠ 0 := by
  have h : Regular v (v^n) 1 ((v^k3)^2) := by simpa using regular_at v n 0 k3 hk
  have hs : v^2*(v^n)^2-(v^k3)^2 ≠ 0 := by
    rw [← pow_mul,← pow_mul,← pow_add]
    exact power_difference_ne v _ _ (by omega)
  have hc : v^4*(v^n)^2-1 ≠ 0 := by
    simpa only [pow_add,pow_mul] using power_minus_ne v (4+n*2) (by omega)
  rw [B_factor v (v^n) ((v^k3)^2) h]
  exact mul_ne_zero (mul_ne_zero (index_ne _ _ _ h) (actual_leaf_diagonal_ne v n 0 k3 hk))
    (div_ne_zero (mul_ne_zero hs hc)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.N_ne) h.x3_ne) h.v_ne)
        (pow_ne_zero _ h.quantum)) h.color3))

#print axioms B_factor
#print axioms B_ne_at
end
end JonesRec.Holonomic.ThirdSourceTensorPhi3Guard811
