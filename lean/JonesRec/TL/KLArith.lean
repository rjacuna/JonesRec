import JonesRec.Engine.Algorithm
import JonesRec.TL.Kappa

/-!
# Arithmetic for the Kauffman–Lins coloured Jones theorem

* The engine's twist eigenvalue: `twist_top` (inside a JW box the block crossing is `B^{xy}`), `twist_succ` (one arc
  slid through the block crossing multiplies by `-B^{-3-x-y}`) and `twist_inv` (`B ↦ B⁻¹` is the negative crossing).
* `jones_normalisation`: the engine's normalisation of `J(N)/[N]` is exactly the standard Kauffman–Lins one,
  `((-1)^n A^{n²+2n})^{-writhe} · closure / Δ_n`.
* Genericity bridges: the engine's hypothesis `[1], …, [L+1] ≠ 0` gives `A² − A⁻² ≠ 0`, `δ ≠ 0` and `Δ_k ≠ 0` for
  `k ≤ L`, for any `δ = -(A² + A⁻²)`.
-/

namespace JonesRec.Engine

variable {K : Type*} [Field K]

theorem twist_top {B : K} (x y : ℕ) : twist B x y (x + y) true = B ^ (x * y) := by
  unfold twist
  have he : (((x + y) * (x + y + 2) : ℕ) : ℤ) - ((x * (x + 2) : ℕ) : ℤ) - ((y * (y + 2) : ℕ) : ℤ)
      = 2 * ((x * y : ℕ) : ℤ) := by push_cast; ring
  simp only [he, if_true, show (x + y - (x + y)) / 2 = 0 by omega, pow_zero, one_mul]
  rw [Int.mul_ediv_cancel_left _ (by norm_num), zpow_natCast]

theorem twist_succ {B : K} (hB : B ≠ 0) (x y z : ℕ) (hz : z ≤ x + y) (hpar : (x + y + z) % 2 = 0) :
    twist B (x + 1) (y + 1) z true = (-B ^ (-3 : ℤ)) * (B ^ (x + y))⁻¹ * twist B x y z true := by
  unfold twist
  simp only [if_true]
  have e1 : ((z * (z + 2) : ℕ) : ℤ) - (((x + 1) * (x + 1 + 2) : ℕ) : ℤ) - (((y + 1) * (y + 1 + 2) : ℕ) : ℤ)
      = (((z * (z + 2) : ℕ) : ℤ) - ((x * (x + 2) : ℕ) : ℤ) - ((y * (y + 2) : ℕ) : ℤ))
        + (-(((x + y : ℕ) : ℤ) + 3)) * 2 := by push_cast; ring
  have e2 : (x + 1 + (y + 1) - z) / 2 = (x + y - z) / 2 + 1 := by omega
  rw [e1, e2, Int.add_mul_ediv_right _ _ (by norm_num : (2 : ℤ) ≠ 0), zpow_add₀ hB, pow_succ, zpow_neg,
    zpow_add₀ hB, zpow_natCast]
  field_simp

theorem twist_inv (A : K) (a b c : ℕ) : twist A⁻¹ a b c true = twist A a b c false := by
  unfold twist
  simp only [if_true, Bool.false_eq_true, if_false, inv_zpow', zpow_neg]

set_option linter.unusedVariables false in
/-- The standard KL normalisation is exactly the engine's (no `h4`: if `[n+1] = 0` both sides are `x / 0 = 0`). -/
theorem jones_normalisation [DecidableEq K] (A : K) (hA : A ≠ 0) (n : ℕ) (w : List ℤ) :
    jones A w n = ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-writhe w) * closure A w n / loop A n := by
  unfold jones loop
  dsimp only
  have hpow : ((A ^ (n ^ 2 + 2 * n) : K)) ^ (-writhe w) = A ^ (-(writhe w * n * (n + 2))) := by
    rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
  have e1 : ((-1 : K) ^ n) ^ (-writhe w) = (-1) ^ ((n : ℤ) * -writhe w) := by
    rw [← zpow_natCast, ← zpow_mul]
  have e2 : ((-1 : K) ^ n) = (-1) ^ (n : ℤ) := (zpow_natCast _ _).symm
  rw [mul_zpow, hpow, e1, e2]
  rcases Int.even_or_odd (n : ℤ) with hn | hn <;> rcases Int.even_or_odd (writhe w) with hw | hw
  · rw [if_pos (Int.even_iff.mp (hn.mul_right _)), (hn.mul_right _).neg_one_zpow, hn.neg_one_zpow]
    ring
  · rw [if_pos (Int.even_iff.mp (hn.mul_right _)), (hn.mul_right _).neg_one_zpow, hn.neg_one_zpow]
    ring
  · have h3 : Odd ((n : ℤ) * (writhe w + 1)) := hn.mul hw.add_one
    rw [if_neg (by have := Int.odd_iff.mp h3; omega), (hw.neg.mul_left _).neg_one_zpow, hn.neg_one_zpow]
    ring
  · rw [if_pos (Int.even_iff.mp (hw.add_one.mul_left _)), (hn.mul hw.neg).neg_one_zpow, hn.neg_one_zpow]
    ring

theorem qint_two (A : K) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) : qint A 2 = A ^ (2 : ℤ) + A ^ (-2 : ℤ) := by
  unfold qint
  rw [div_eq_iff h4, show ((2 * 2 : ℕ) : ℤ) = 2 * 2 by norm_num, show -((2 : ℤ) * 2) = (-2) * 2 by norm_num,
    zpow_mul, zpow_mul]
  simp only [zpow_ofNat]
  ring

end JonesRec.Engine

namespace JonesRec.TLC

variable {K : Type*} [Field K]

/-- `[1] ≠ 0` forces `A² − A⁻² ≠ 0` (= `sub_ne_zero_of_qint_one`, restated so as not to import the tensor model). -/
theorem h4_of_qint (A : K) (hq : Engine.qint A 1 ≠ 0) : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0 := by
  intro h; apply hq; unfold Engine.qint; rw [h]; simp

theorem δ_ne_of_qint (A : K) {δ : K} (hδ : δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))
    (hq1 : Engine.qint A 1 ≠ 0) (hq2 : Engine.qint A 2 ≠ 0) : δ ≠ 0 := by
  rw [hδ, ← Engine.qint_two A (h4_of_qint A hq1)]
  exact neg_ne_zero.mpr hq2

/-- `[k + 1] ≠ 0` for `k ≤ L` is `JW.Δ δ k ≠ 0` for `k ≤ L`, at `δ = -(A² + A⁻²)`. -/
theorem Δ_ne_of_qint (A : K) (hA : A ≠ 0) {δ : K} (hδ : δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (L : ℕ)
    (hq : ∀ k, 1 ≤ k → k ≤ L + 1 → Engine.qint A k ≠ 0) : ∀ k ≤ L, JW.Δ δ k ≠ 0 := by
  intro k hk
  have h4 := h4_of_qint A (hq 1 le_rfl (by omega))
  rw [Δ_eq_loop' A hA h4 hδ k, Engine.loop]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (hq (k + 1) (by omega) (by omega))

end JonesRec.TLC

#print axioms JonesRec.Engine.twist_top
#print axioms JonesRec.Engine.twist_succ
#print axioms JonesRec.Engine.twist_inv
#print axioms JonesRec.Engine.jones_normalisation
#print axioms JonesRec.Engine.qint_two
#print axioms JonesRec.TLC.h4_of_qint
#print axioms JonesRec.TLC.δ_ne_of_qint
#print axioms JonesRec.TLC.Δ_ne_of_qint
