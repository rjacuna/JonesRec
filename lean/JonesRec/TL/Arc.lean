import JonesRec.TL.Braid
set_option linter.unusedSimpArgs false

/-! # Cups and block crossings: the arc lemma

Local moves of a cup against the elementary and block crossings of `Braid.lean`:
* the kink `X_cup_kink` (`X ∘ cup = -B⁻³ cup`) and Reidemeister II with a cup (`XX_cup`, `XX_cup'`);
* far commutation of a cup with crossings to its right (`cup_X_right`, `cup_Xab_right`);
* block Reidemeister II (`Xab_cup_A`, `Xab_cup_B`);
* the layered braid identity `layered` (splits, one far commutation, one block Yang–Baxter);
* **`arc`**: the arc joining the last strand of the `(x+1)`-block to the first of the `(y+1)`-block slides through
  the block crossing, leaving one kink `-B⁻³` and the within-block crossings. This is the inductive step of
  Masbaum–Vogel Theorem 3 (`HalfTwist.lean`). -/

namespace JonesRec
namespace TLC
universe u
namespace TLCat

variable {K : Type*} [Field K] (T : TLCat.{u} K)

section Arc
variable {B : K}

/-- A crossing composed on the left, expanded. -/
theorem X_comp {m : ℕ} (n i : ℕ) (c : T.Hom m n) :
    T.comp (T.X B n i) c = B • c + B⁻¹ • T.comp (T.e n i) c := by
  rw [X, T.comp_add_left, T.comp_smul_left, T.comp_smul_left, one_def, T.id_comp]

/-- `e_{i+1} ∘ cup_i = δ cup_i`. -/
theorem e_cup_loop (n i : ℕ) (hi : i ≤ n) :
    T.comp (T.e (n + 2) (i + 1)) (T.cup n i) = T.δ • T.cup n i := by
  rw [T.e_eq n i hi, T.comp_assoc, T.loop n i hi, T.comp_smul_right, T.comp_id]

/-- `e_{i+1} ∘ cup_{i+1} = cup_i` (zigzag). -/
theorem e_cup_zig (n i : ℕ) (hi : i + 1 ≤ n) :
    T.comp (T.e (n + 2) (i + 1)) (T.cup n (i + 1)) = T.cup n i := by
  rw [T.e_eq n i (by omega), T.comp_assoc, T.zig' n i hi, T.comp_id]

/-- `e_{i+2} ∘ cup_i = cup_{i+1}` (zigzag). -/
theorem e_cup_zag (n i : ℕ) (hi : i + 1 ≤ n) :
    T.comp (T.e (n + 2) (i + 2)) (T.cup n i) = T.cup n (i + 1) := by
  rw [T.e_eq n (i + 1) hi, T.comp_assoc, T.zag' n i hi, T.comp_id]

theorem kink_scalar (hB : B ≠ 0) (hδ : HδB T B) : B + B⁻¹ * T.δ = -B ^ (-3 : ℤ) := by
  rw [hδ]; field_simp; ring

theorem loop_scalar (hB : B ≠ 0) (hδ : HδB T B) : B * B + B⁻¹ * (B * T.δ) + B⁻¹ * B⁻¹ = 0 := by
  rw [hδ]; field_simp; ring

/-- The kink (Reidemeister I with framing): `μ₁ = -B⁻³`. -/
theorem X_cup_kink (hB : B ≠ 0) (hδ : HδB T B) (n i : ℕ) (hi : i ≤ n) :
    T.comp (T.X B (n + 2) (i + 1)) (T.cup n i) = (-B ^ (-3 : ℤ)) • T.cup n i := by
  rw [X_comp, T.e_cup_loop n i hi, smul_smul, ← add_smul, T.kink_scalar hB hδ]

/-- Reidemeister II with a cup (a strand passes over both ends). -/
theorem XX_cup (hB : B ≠ 0) (hδ : HδB T B) (n i : ℕ) (hi : i + 1 ≤ n) :
    T.comp (T.X B (n + 2) (i + 2) * T.X B (n + 2) (i + 1)) (T.cup n (i + 1)) = T.cup n i := by
  have hl : T.comp (T.e (n + 2) (i + 2)) (T.cup n (i + 1)) = T.δ • T.cup n (i + 1) := T.e_cup_loop n (i + 1) hi
  rw [mul_def, T.comp_assoc, T.X_comp (n + 2) (i + 1) (T.cup n (i + 1)), T.e_cup_zig n i hi, T.comp_add_right,
    T.comp_smul_right, T.comp_smul_right, X_comp, X_comp, hl, T.e_cup_zag n i hi]
  have hs := T.loop_scalar hB hδ
  have h1 : B * B⁻¹ = 1 := mul_inv_cancel₀ hB
  calc B • (B • T.cup n (i + 1) + B⁻¹ • T.δ • T.cup n (i + 1))
        + B⁻¹ • (B • T.cup n i + B⁻¹ • T.cup n (i + 1))
      = (B * B + B⁻¹ * (B * T.δ) + B⁻¹ * B⁻¹) • T.cup n (i + 1) + (B⁻¹ * B) • T.cup n i := by module
    _ = T.cup n i := by rw [hs, inv_mul_cancel₀ hB, zero_smul, one_smul, zero_add]

theorem XX_cup' (hB : B ≠ 0) (hδ : HδB T B) (n i : ℕ) (hi : i + 1 ≤ n) :
    T.comp (T.X B (n + 2) (i + 1) * T.X B (n + 2) (i + 2)) (T.cup n i) = T.cup n (i + 1) := by
  rw [mul_def, T.comp_assoc, T.X_comp (n + 2) (i + 2) (T.cup n i), T.e_cup_zag n i hi, T.comp_add_right,
    T.comp_smul_right, T.comp_smul_right, X_comp, X_comp, T.e_cup_loop n i (by omega), T.e_cup_zig n i hi]
  have hs := T.loop_scalar hB hδ
  calc B • (B • T.cup n i + B⁻¹ • T.δ • T.cup n i) + B⁻¹ • (B • T.cup n (i + 1) + B⁻¹ • T.cup n i)
      = (B * B + B⁻¹ * (B * T.δ) + B⁻¹ * B⁻¹) • T.cup n i + (B⁻¹ * B) • T.cup n (i + 1) := by module
    _ = T.cup n (i + 1) := by rw [hs, inv_mul_cancel₀ hB, zero_smul, one_smul, zero_add]

/-- The cap–cup far right of a cup commutes with it (indices up by two). -/
theorem cup_e_right (n k i : ℕ) (hki : k + 1 ≤ i) :
    T.comp (T.cup n k) (T.e n i) = T.comp (T.e (n + 2) (i + 2)) (T.cup n k) := by
  by_cases hin : i < n
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
    have h := T.cup_e_far_right N k (i - k - 1) (by omega)
    rw [show k + 3 + (i - k - 1) = i + 2 by omega, show k + 1 + (i - k - 1) = i by omega] at h
    exact h.symm
  · rw [T.e_of_ge n i (by omega), T.e_of_ge (n + 2) (i + 2) (by omega), T.comp_zero, T.zero_comp]

/-- A cup commutes with a crossing far to its right (indices move up by two). -/
theorem cup_X_right (n k i : ℕ) (hki : k + 1 ≤ i) :
    T.comp (T.cup n k) (T.X B n i) = T.comp (T.X B (n + 2) (i + 2)) (T.cup n k) := by
  rw [X_comp, X, T.comp_add_right, T.comp_smul_right, T.comp_smul_right, one_def, T.comp_id,
    T.cup_e_right n k i hki]

theorem cup_mul {n k : ℕ} {x y : T.End n} {x' y' : T.End (n + 2)}
    (hx : T.comp (T.cup n k) x = T.comp x' (T.cup n k)) (hy : T.comp (T.cup n k) y = T.comp y' (T.cup n k)) :
    T.comp (T.cup n k) (x * y) = T.comp (x' * y') (T.cup n k) := by
  rw [mul_def, mul_def, ← T.comp_assoc, hx, T.comp_assoc, hy, T.comp_assoc]

theorem cup_sOver_right (n k k' b : ℕ) (hk : k ≤ k') :
    T.comp (T.cup n k) (T.sOver B n k' b) = T.comp (T.sOver B (n + 2) (k' + 2) b) (T.cup n k) := by
  induction b with
  | zero => simp only [sOver, one_def, T.comp_id, T.id_comp]
  | succ b ih =>
    rw [sOver, sOver, show k' + 2 + b + 1 = k' + b + 1 + 2 by omega]
    exact T.cup_mul (T.cup_X_right n k _ (by omega)) ih

theorem cup_Xab_right (n k k' a b : ℕ) (hk : k ≤ k') :
    T.comp (T.cup n k) (T.Xab B n k' a b) = T.comp (T.Xab B (n + 2) (k' + 2) a b) (T.cup n k) := by
  induction a with
  | zero => simp only [Xab, one_def, T.comp_id, T.id_comp]
  | succ a ih =>
    rw [Xab_succ, Xab_succ, show k' + 2 + a = k' + a + 2 by omega]
    exact T.cup_mul ih (T.cup_sOver_right n k _ b (by omega))

/-- Block Reidemeister II: a block passes over a cup. -/
theorem Xab_cup_A (hB : B ≠ 0) (hδ : HδB T B) (n k x : ℕ) (h : k + x ≤ n) :
    T.comp (T.Xab B (n + 2) k x 2) (T.cup n (k + x)) = T.cup n k := by
  induction x generalizing k with
  | zero => rw [Xab_zero, one_def, T.id_comp]; rfl
  | succ x ih =>
    have hs : T.sOver B (n + 2) k 2 = T.X B (n + 2) (k + 2) * T.X B (n + 2) (k + 1) := by
      simp [sOver]
    rw [Xab_succ_left, mul_def, T.comp_assoc, show k + (x + 1) = k + 1 + x by omega,
      ih (k + 1) (by omega), hs, T.XX_cup hB hδ n k (by omega)]

/-- Block Reidemeister II: a cup passes under a block. -/
theorem Xab_cup_B (hB : B ≠ 0) (hδ : HδB T B) (n k y : ℕ) (h : k + y ≤ n) :
    T.comp (T.Xab B (n + 2) k 2 y) (T.cup n k) = T.cup n (k + y) := by
  induction y generalizing k with
  | zero =>
    have h0 : T.Xab B (n + 2) k 2 0 = 1 := by simp [Xab, sOver]
    rw [h0, one_def, T.id_comp]; rfl
  | succ y ih =>
    have hs : T.sLeft B (n + 2) k 2 = T.X B (n + 2) (k + 1) * T.X B (n + 2) (k + 2) := by
      simp [sLeft]
    rw [Xab_succ_right, mul_def, T.comp_assoc, hs, T.XX_cup' hB hδ n k (by omega),
      ih (k + 1) (by omega), show k + 1 + y = k + (y + 1) by omega]

/-- The layered braid identity: splits, one far commutation and one `Xab_YB` with blocks `(x, 1, y)` at `k + 1`. -/
theorem layered (hB : B ≠ 0) (hδ : HδB T B) (N k x y : ℕ) (h : k + x + y + 2 ≤ N) :
    T.sOver B N k y * T.sLeft B N (k + y + 1) x * T.Xab B N (k + 1) x y * T.sLeft B N k x
        * T.sOver B N (k + x + 1) y
      = T.Xab B N k 2 y * T.Xab B N (k + 2) x y * T.Xab B N k x 2 := by
  have hL : T.Xab B N k 2 y = T.Xab B N k 1 y * T.Xab B N (k + 1) 1 y := T.Xab_split_left N k 1 1 y
  have hR : T.Xab B N k x 2 = T.Xab B N (k + 1) x 1 * T.Xab B N k x 1 := T.Xab_split_right N k x 1 1
  have hc : T.Xab B N k x 1 * T.Xab B N (k + x + 1) 1 y = T.Xab B N (k + x + 1) 1 y * T.Xab B N k x 1 :=
    T.Xab_comm_far N k x 1 (k + x + 1) 1 y le_rfl
  have hYB : T.Xab B N (k + y + 1) x 1 * T.Xab B N (k + 1) x y * T.Xab B N (k + x + 1) 1 y
      = T.Xab B N (k + 1) 1 y * T.Xab B N (k + 2) x y * T.Xab B N (k + 1) x 1 := by
    have := T.Xab_YB hB hδ N (k + 1) x 1 y (by omega)
    rwa [show k + 1 + y = k + y + 1 by omega, show k + 1 + x = k + x + 1 by omega,
      show k + 1 + 1 = k + 2 by omega] at this
  have hYB' : ∀ s : T.End N, T.Xab B N (k + y + 1) x 1 * (T.Xab B N (k + 1) x y * (T.Xab B N (k + x + 1) 1 y * s))
      = T.Xab B N (k + 1) 1 y * (T.Xab B N (k + 2) x y * (T.Xab B N (k + 1) x 1 * s)) := by
    intro s; simp only [← mul_assoc]; rw [hYB]
  rw [sOver_eq_Xab, sOver_eq_Xab, sLeft_eq_Xab, sLeft_eq_Xab, hL, hR]
  simp only [mul_assoc]
  rw [hc, hYB']

/-- **The arc lemma**: the arc joining the last strand of the `(x+1)`-block to the first of the `(y+1)`-block
slides through the block crossing, leaving one kink and the within-block crossings `R`. -/
theorem arc (hB : B ≠ 0) (hδ : HδB T B) (n k x y : ℕ) (h : k + x + y ≤ n) :
    T.comp (T.sOver B (n + 2) k y * T.sLeft B (n + 2) (k + y + 1) x * T.Xab B (n + 2) k (x + 1) (y + 1))
        (T.cup n (k + x))
      = (-B ^ (-3 : ℤ)) • T.comp (T.cup n (k + y)) (T.Xab B n k x y) := by
  -- S1
  have hS1 : T.Xab B (n + 2) k (x + 1) (y + 1)
      = T.Xab B (n + 2) k x (y + 1) * T.sOver B (n + 2) (k + x + 1) y * T.X B (n + 2) (k + x + 1) := by
    rw [Xab_succ, sOver_succ', mul_assoc]
  -- S3
  have hS3 : T.Xab B (n + 2) k x (y + 1) = T.Xab B (n + 2) (k + 1) x y * T.sLeft B (n + 2) k x :=
    T.Xab_succ_right (n + 2) k x y
  have hlay := T.layered hB hδ (n + 2) k x y (by omega)
  have hre : T.sOver B (n + 2) k y * T.sLeft B (n + 2) (k + y + 1) x
        * (T.Xab B (n + 2) (k + 1) x y * T.sLeft B (n + 2) k x * T.sOver B (n + 2) (k + x + 1) y
          * T.X B (n + 2) (k + x + 1))
      = T.sOver B (n + 2) k y * T.sLeft B (n + 2) (k + y + 1) x * T.Xab B (n + 2) (k + 1) x y
          * T.sLeft B (n + 2) k x * T.sOver B (n + 2) (k + x + 1) y * T.X B (n + 2) (k + x + 1) := by
    simp only [mul_assoc]
  rw [hS1, hS3, hre, hlay, T.mul_def _ (T.X B (n + 2) (k + x + 1)), T.comp_assoc,
    T.X_cup_kink hB hδ n (k + x) (by omega), T.comp_smul_right]
  congr 1
  -- S4–S7
  rw [mul_def, mul_def, T.comp_assoc, T.comp_assoc, T.Xab_cup_A hB hδ n k x (by omega),
    ← T.cup_Xab_right n k k x y le_rfl, ← T.comp_assoc, T.Xab_cup_B hB hδ n k y (by omega)]

end Arc
end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.layered
#print axioms JonesRec.TLC.TLCat.arc
