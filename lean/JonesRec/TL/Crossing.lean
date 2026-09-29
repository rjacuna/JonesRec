import JonesRec.TL.TetMain
set_option linter.unusedSimpArgs false

/-! # Elementary Kauffman crossings in a Temperley–Lieb category

`X B n i = B·1 + B⁻¹·e_i` on strands `i, i+1` of `n` (`B = A`: positive crossing, `B = A⁻¹`: negative).
With the loop value `δ = -(B² + B⁻²)` (`HδB`), the crossings are invertible (`X_mul_X_inv`), far crossings
commute (`X_comm`), they satisfy the mixed relations `X_X_e`, `X_X_e'`, and inside a Jones–Wenzl box they
act as the scalar `B` (`fsh_mul_X`, `X_mul_fsh`). -/

namespace JonesRec
namespace TLC
universe u
namespace TLCat

variable {K : Type*} [Field K] (T : TLCat.{u} K)

section Cross
variable (B : K)

/-- The elementary Kauffman crossing on strands `i, i+1` of `n`: `B·1 + B⁻¹·e_i` (B = A: positive,
B = A⁻¹: negative).  Out of range (`e n i = 0`) it is `B·1`, a harmless junk value. -/
noncomputable def X (n i : ℕ) : T.End n := B • (1 : T.End n) + B⁻¹ • T.e n i

variable {B}

/-- The loop value in terms of the crossing parameter; symmetric under `B ↦ B⁻¹`. -/
abbrev HδB (T : TLCat.{u} K) (B : K) : Prop := T.δ = -(B ^ (2 : ℤ) + B ^ (-2 : ℤ))

theorem HδB.inv {B : K} (h : HδB T B) : HδB T B⁻¹ := by
  unfold HδB at *; rw [h, inv_zpow', inv_zpow', neg_neg]; ring

theorem X_mul_X_inv (hB : B ≠ 0) (hδ : HδB T B) (n i : ℕ) (h1 : 1 ≤ i) (h2 : i < n) :
    T.X B n i * T.X B⁻¹ n i = 1 := by
  have he : T.e n i * T.e n i = T.δ • T.e n i := (T.tl n).sq i h1 h2
  unfold X
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, he, smul_smul, inv_inv]
  rw [hδ, mul_inv_cancel₀ hB, one_smul]
  rw [add_assoc, ← add_smul]
  have hs : B⁻¹ * B⁻¹ + (B * B + B⁻¹ * B * -(B ^ (2 : ℤ) + B ^ (-2 : ℤ))) = 0 := by
    field_simp; ring
  rw [← add_smul (B⁻¹ * B⁻¹), hs, zero_smul, add_zero]

/-! ### Far commutation -/

theorem e_comm_le (n i j : ℕ) (h : i + 2 ≤ j) : T.e n i * T.e n j = T.e n j * T.e n i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [T.e_zero, zero_mul, mul_zero]
  by_cases hj : j < n
  · exact (T.tl n).far i j hi h hj
  · rw [T.e_of_ge n j (by omega), zero_mul, mul_zero]

theorem e_comm (n i j : ℕ) (h : i + 2 ≤ j ∨ j + 2 ≤ i) : T.e n i * T.e n j = T.e n j * T.e n i := by
  rcases h with h | h
  · exact T.e_comm_le n i j h
  · exact (T.e_comm_le n j i h).symm

theorem e_X_comm (n i j : ℕ) (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    T.e n i * T.X B n j = T.X B n j * T.e n i := by
  unfold X
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    T.e_comm n i j h]

theorem X_comm (n i j : ℕ) (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    T.X B n i * T.X B n j = T.X B n j * T.X B n i := by
  show (B • 1 + B⁻¹ • T.e n i) * T.X B n j = T.X B n j * (B • 1 + B⁻¹ • T.e n i)
  rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, one_mul, mul_one,
    T.e_X_comm n i j h]

/-! ### The mixed relations -/

theorem hδB_sum (hB : B ≠ 0) (hδ : HδB T B) : B * B + T.δ + B⁻¹ * B⁻¹ = 0 := by
  rw [hδ]; field_simp; ring

/-- The mixed relation: both sides are `e_{i+1} e_i`. -/
theorem X_X_e (hB : B ≠ 0) (hδ : HδB T B) (n i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 < n) :
    T.X B n i * T.X B n (i + 1) * T.e n i = T.e n (i + 1) * (T.X B n i * T.X B n (i + 1)) := by
  have hsq : T.e n i * T.e n i = T.δ • T.e n i := (T.tl n).sq i h1 (by show i < n; omega)
  have hsq' : T.e n (i + 1) * T.e n (i + 1) = T.δ • T.e n (i + 1) := (T.tl n).sq (i + 1) (by omega) h2
  have hup : T.e n i * (T.e n (i + 1) * T.e n i) = T.e n i := by
    rw [← mul_assoc]; exact (T.tl n).up i h1 h2
  have hdn : T.e n (i + 1) * (T.e n i * T.e n (i + 1)) = T.e n (i + 1) := by
    rw [← mul_assoc]; exact (T.tl n).down i h1 h2
  have hs := T.hδB_sum hB hδ
  have hL : T.X B n i * T.X B n (i + 1) * T.e n i = T.e n (i + 1) * T.e n i := by
    unfold X
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc, hsq, hup,
      smul_smul]
    simp only [smul_add, smul_smul, mul_inv_cancel_left₀ hB, inv_mul_cancel_left₀ hB, mul_inv_cancel₀ hB,
      inv_mul_cancel₀ hB, one_smul]
    linear_combination (norm := module) hs • T.e n i
  have hR : T.e n (i + 1) * (T.X B n i * T.X B n (i + 1)) = T.e n (i + 1) * T.e n i := by
    unfold X
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← mul_assoc, hsq',
      smul_smul]
    simp only [mul_assoc, hdn]
    simp only [smul_add, smul_smul, mul_inv_cancel_left₀ hB, inv_mul_cancel_left₀ hB, mul_inv_cancel₀ hB,
      inv_mul_cancel₀ hB, one_smul]
    linear_combination (norm := module) hs • T.e n (i + 1)
  rw [hL, hR]

/-- The mirror mixed relation: both sides are `e_i e_{i+1}`. -/
theorem X_X_e' (hB : B ≠ 0) (hδ : HδB T B) (n i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 < n) :
    T.X B n (i + 1) * T.X B n i * T.e n (i + 1) = T.e n i * (T.X B n (i + 1) * T.X B n i) := by
  have hsq : T.e n i * T.e n i = T.δ • T.e n i := (T.tl n).sq i h1 (by show i < n; omega)
  have hsq' : T.e n (i + 1) * T.e n (i + 1) = T.δ • T.e n (i + 1) := (T.tl n).sq (i + 1) (by omega) h2
  have hup : T.e n i * (T.e n (i + 1) * T.e n i) = T.e n i := by
    rw [← mul_assoc]; exact (T.tl n).up i h1 h2
  have hdn : T.e n (i + 1) * (T.e n i * T.e n (i + 1)) = T.e n (i + 1) := by
    rw [← mul_assoc]; exact (T.tl n).down i h1 h2
  have hs := T.hδB_sum hB hδ
  have hL : T.X B n (i + 1) * T.X B n i * T.e n (i + 1) = T.e n i * T.e n (i + 1) := by
    unfold X
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc, hsq', hdn,
      smul_smul]
    simp only [smul_add, smul_smul, mul_inv_cancel_left₀ hB, inv_mul_cancel_left₀ hB, mul_inv_cancel₀ hB,
      inv_mul_cancel₀ hB, one_smul]
    linear_combination (norm := module) hs • T.e n (i + 1)
  have hR : T.e n i * (T.X B n (i + 1) * T.X B n i) = T.e n i * T.e n (i + 1) := by
    unfold X
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← mul_assoc, hsq,
      smul_smul]
    simp only [mul_assoc, hup]
    simp only [smul_add, smul_smul, mul_inv_cancel_left₀ hB, inv_mul_cancel_left₀ hB, mul_inv_cancel₀ hB,
      inv_mul_cancel₀ hB, one_smul]
    linear_combination (norm := module) hs • T.e n i
  rw [hL, hR]

/-! ### Absorption into a Jones–Wenzl box -/

/-- A crossing inside a Jones–Wenzl box is the scalar `B` (box on the left). -/
theorem fsh_mul_X (n k a j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < a) (hka : k + a ≤ n)
    (hΔ : JW.Good (T.tlShift n k) a) : T.fsh n k a * T.X B n (k + j) = B • T.fsh n k a := by
  have h0 : T.fsh n k a * T.e n (k + j) = 0 :=
    JW.f_mul_e (T.tlShift n k) a (by simp only [tlShift_N]; omega) hΔ hj1 hj2
  unfold X
  rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, h0, smul_zero, add_zero]

/-- A crossing inside a Jones–Wenzl box is the scalar `B` (box on the right). -/
theorem X_mul_fsh (n k a j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < a) (hka : k + a ≤ n)
    (hΔ : JW.Good (T.tlShift n k) a) : T.X B n (k + j) * T.fsh n k a = B • T.fsh n k a := by
  have h0 : T.e n (k + j) * T.fsh n k a = 0 :=
    JW.e_mul_f (T.tlShift n k) a (by simp only [tlShift_N]; omega) hΔ hj1 hj2
  unfold X
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, h0, smul_zero, add_zero]

/-- Crossings are generated. -/
theorem X_mem_gen (n i : ℕ) : (T.X B n i : T.Hom n n) ∈ T.Gen n n :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (T.id_mem_gen n)) (Submodule.smul_mem _ _ (T.e_mem_gen n i))

end Cross
end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.X_mul_X_inv
#print axioms JonesRec.TLC.TLCat.X_comm
#print axioms JonesRec.TLC.TLCat.X_X_e
#print axioms JonesRec.TLC.TLCat.X_X_e'
#print axioms JonesRec.TLC.TLCat.fsh_mul_X
#print axioms JonesRec.TLC.TLCat.X_mul_fsh
#print axioms JonesRec.TLC.TLCat.X_mem_gen
