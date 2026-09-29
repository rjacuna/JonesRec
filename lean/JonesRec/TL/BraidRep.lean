import JonesRec.TL.HalfTwist
import JonesRec.TL.TreeChange

/-!
# The cabled braid acts on the y-trees by the engine's matrices (plan §3.8, F8)

* `sigma1_vY`: the block crossing of cables 1–2 (`Xab (3n) 0 n n`) is diagonal on the y-trees `vY n n j y`,
  with eigenvalue `twist B n n y` (Theorem 3 under `wrn n`).
* `sigma2_vE`: the block crossing of cables 2–3 (`Xab (3n) n n n`) is diagonal on the e-trees `vE`
  (Theorem 3 inside `shiftL n`).
* `cross`, `cable`: the cabled letter and the cabled braid (first letter applied first).
* **`cross_vY`**: the matrix of a cabled letter on the y-trees is `Engine.rho` (row convention), at generic `A`.
* **`cable_vY`**: the matrix of the cabled braid is the ordered product `(w.map rho).prod`.
* **`cross_inv`**: the negative letter is the inverse of the positive one.
-/

namespace JonesRec
namespace TLC
universe u
namespace TLCat

open Matrix

variable {K : Type*} [Field K] (T : TLCat.{u} K)

section Rep
variable {B : K}

/-- `σ₁` is diagonal on the y-trees. -/
theorem sigma1_vY (hB : B ≠ 0) (hδ : HδB T B) (n j y : ℕ) (hΔ : ∀ k ≤ n + n, JW.Δ T.δ k ≠ 0) :
    T.comp (T.Xab B (n + n + n) 0 n n) (T.vY n n j y) = Engine.twist B n n y true • T.vY n n j y := by
  rw [vY, ← T.wrn_Xab (n + n) 0 n n n (by omega), ← T.comp_assoc, ← T.wrn_comp,
    T.twist_VgM' hB hδ (n + n) n n y rfl hΔ, T.wrn_smul, T.comp_smul_left]

/-- `σ₂` is diagonal on the e-trees. -/
theorem sigma2_vE (hB : B ≠ 0) (hδ : HδB T B) (hδ0 : T.δ ≠ 0) (n j e : ℕ) (hΔ : ∀ k ≤ n + n, JW.Δ T.δ k ≠ 0) :
    T.comp (T.Xab B (n + n + n) n n n) (T.vE hδ0 n n j e) = Engine.twist B n n e true • T.vE hδ0 n n j e := by
  have hL := (T.shiftL n hδ0).twist_VgM' hB hδ (n + n) n n e rfl hΔ
  rw [T.shiftL_Xab hδ0 n (n + n) 0 n n (by omega)] at hL
  rw [vE, ← T.comp_assoc, T.Xab_eqH, T.comp_assoc, ← T.comp_assoc (T.Xab B (n + (n + n)) n n n)]
  erw [hL, T.comp_smul_left, T.comp_smul_right]

end Rep

/-! ### The cabled braid and its matrices -/

/-- The cabled letter on `3n` strands: `±1` (and every letter of `natAbs ≠ 2`, as `Engine.rho`) on cables 1–2,
`±2` on cables 2–3; the sign chooses `B = A` or `B = A⁻¹`. -/
noncomputable def cross (A : K) (n : ℕ) (l : ℤ) : T.End (n + n + n) :=
  T.Xab (if 0 < l then A else A⁻¹) (n + n + n) (if l.natAbs = 2 then n else 0) n n

/-- The cabled braid; the FIRST letter is applied first (bottom), so that matrices multiply in word order. -/
noncomputable def cable (A : K) (n : ℕ) : List ℤ → T.End (n + n + n)
  | [] => 1
  | l :: w => cable A n w * T.cross A n l

/-- The negative cabled letter is the inverse of the positive one (every elementary crossing switched). -/
theorem cross_inv (A : K) (hA : A ≠ 0) (hδA : HδB T A) (n : ℕ) (l : ℤ) (hl : 0 < l) :
    T.cross A n (-l) * T.cross A n l = 1 := by
  have h1 : ¬ (0 < -l) := by omega
  simp only [cross, h1, hl, if_true, if_false, Int.natAbs_neg]
  exact T.Xab_inv hA hδA _ _ n n (by split_ifs <;> omega)

variable [DecidableEq K]

/-- **The matrix of a cabled letter on the y-trees is the engine's `rho`** (row convention). -/
theorem cross_vY (D : Dagger T) (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : HδB T A) {L : ℕ} (hg : QSeries.Generic (A ^ 2) L)
    (n j : ℕ) (hL : 6 * (2 * n + j) + 8 ≤ L) (hj : j ≤ 3 * n) (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0)
    (l : ℤ) (i : Fin (Engine.dim n j)) :
    T.comp (T.cross A n l) (T.vY n n j ((Engine.channels n j).get i)) =
      ∑ i', Engine.rho A n j l i i' • T.vY n n j ((Engine.channels n j).get i') := by
  obtain ⟨B, hBdef⟩ : ∃ B : K, B = if 0 < l then A else A⁻¹ := ⟨_, rfl⟩
  have hB : B ≠ 0 := by
    rw [hBdef]; split_ifs
    · exact hA
    · exact inv_ne_zero hA
  have hδB : HδB T B := by
    rw [hBdef]; split_ifs
    · exact hδA
    · exact HδB.inv T hδA
  have ht : ∀ c, Engine.twist B n n c true = Engine.twist A n n c (decide (0 < l)) := by
    intro c
    by_cases hp : 0 < l
    · simp only [hBdef, hp, if_true, decide_true]
    · simp only [hBdef, hp, if_false, decide_false, Engine.twist_inv]
  have hΔ2 : ∀ k ≤ n + n, JW.Δ T.δ k ≠ 0 := fun k hk => hΔ k (by omega)
  have hcross : T.cross A n l = T.Xab B (n + n + n) (if l.natAbs = 2 then n else 0) n n := by
    rw [cross, hBdef]
  rw [hcross, Engine.rho]
  by_cases h2 : l.natAbs = 2
  · rw [if_pos h2, if_pos h2, Engine.sigma2]
    refine T.sigma_vY D hδ0 A hA h4 hδA hg n j hL hj hΔ _ _ (fun k => ?_) i
    rw [T.sigma2_vE hB hδB hδ0 n j _ hΔ2, ht]
    rfl
  · rw [if_neg h2, if_neg h2, Engine.sigma1, T.sigma1_vY hB hδB n j _ hΔ2, ht]
    simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rfl

/-- **The matrix of the cabled braid on the y-trees is the ordered product of the letters' matrices.** -/
theorem cable_vY (D : Dagger T) (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : HδB T A) {L : ℕ} (hg : QSeries.Generic (A ^ 2) L)
    (n j : ℕ) (hL : 6 * (2 * n + j) + 8 ≤ L) (hj : j ≤ 3 * n) (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0)
    (w : List ℤ) (i : Fin (Engine.dim n j)) :
    T.comp (T.cable A n w) (T.vY n n j ((Engine.channels n j).get i)) =
      ∑ i', (w.map (Engine.rho A n j)).prod i i' • T.vY n n j ((Engine.channels n j).get i') := by
  induction w generalizing i with
  | nil =>
    simp only [cable, List.map_nil, List.prod_nil, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [T.one_def, T.id_comp]
  | cons l w ih =>
    rw [cable, T.mul_def, T.comp_assoc, T.cross_vY D hδ0 A hA h4 hδA hg n j hL hj hΔ l i]
    have hlin := map_sum (T.compL (T.cable A n w))
      (fun i' => Engine.rho A n j l i i' • T.vY n n j ((Engine.channels n j).get i')) Finset.univ
    simp only [compL, LinearMap.coe_mk, AddHom.coe_mk] at hlin
    rw [hlin]
    simp only [T.comp_smul_right, ih, Finset.smul_sum, smul_smul, List.map_cons, List.prod_cons,
      Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.sigma1_vY
#print axioms JonesRec.TLC.TLCat.sigma2_vE
#print axioms JonesRec.TLC.TLCat.cross_vY
#print axioms JonesRec.TLC.TLCat.cable_vY
#print axioms JonesRec.TLC.TLCat.cross_inv
