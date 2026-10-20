import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Fin

/-! The channel-weight and moment formulas of symbolic_fusion_runtime/run.py.
A finite type covers the reachable fused states, with missing dictionary entries
represented by zero. The local TL proofs must supply the diagonal pairing and
loop eigenvalue hypotheses; this file proves the subsequent assembly formulas.
-/
namespace JonesRec.SkeinUV.Gluing
noncomputable section
open scoped BigOperators
variable {K S C M : Type*} [Field K] [Fintype S] [Fintype C] [DecidableEq C]
variable [AddCommGroup M] [Module K M]

def combination (basis : S → M) (coeff : S → K) : M := ∑ s, coeff s • basis s

def powerApply (T : M →ₗ[K] M) : ℕ → M → M
  | 0, v => v
  | j+1, v => T (powerApply T j v)

def weights (channel : S → C) (norm left right : S → K) (c : C) : K :=
  ∑ s, if channel s = c then left s * right s * norm s else 0

def moment (channel : S → C) (norm left right : S → K) (eigen : C → K) (j : ℕ) : K :=
  ∑ c, weights channel norm left right c * eigen c ^ j

theorem moment_regroup (channel : S → C) (norm left right : S → K)
    (eigen : C → K) (j : ℕ) :
    moment channel norm left right eigen j =
      ∑ s, left s * right s * norm s * eigen (channel s) ^ j := by
  classical
  unfold moment weights
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp [ite_mul]

omit [Fintype S] [Fintype C] [DecidableEq C] in
theorem power_basis (basis : S → M) (channel : S → C) (eigen : C → K)
    (T : M →ₗ[K] M) (hloop : ∀ s, T (basis s) = eigen (channel s) • basis s)
    (j : ℕ) (s : S) :
    powerApply T j (basis s) = eigen (channel s)^j • basis s := by
  induction j with
  | zero => simp [powerApply]
  | succ j ih => rw [powerApply, ih, map_smul, hloop, smul_smul, pow_succ]

omit [Fintype C] [DecidableEq C] in
theorem power_combination (basis : S → M) (channel : S → C) (eigen : C → K)
    (T : M →ₗ[K] M) (hloop : ∀ s, T (basis s) = eigen (channel s) • basis s)
    (j : ℕ) (coeff : S → K) :
    powerApply T j (combination basis coeff) =
      combination basis (fun s => coeff s * eigen (channel s)^j) := by
  induction j with
  | zero => simp [powerApply, combination]
  | succ j ih =>
    rw [powerApply, ih]
    simp only [combination, map_sum, map_smul, hloop, smul_smul, pow_succ, mul_assoc]

/-- Closing two fused halves is diagonal in the common fusion-tree basis. -/
theorem diagonal_pairing [DecidableEq S] (basis : S → M)
    (pair : M →ₗ[K] M →ₗ[K] K) (norm left right : S → K)
    (hdiag : ∀ s t, pair (basis s) (basis t) = if s=t then norm s else 0) :
    pair (combination basis left) (combination basis right) =
      ∑ s, left s * right s * norm s := by
  simp [combination, map_sum, map_smul, hdiag, smul_eq_mul, mul_assoc, mul_left_comm]

/-- The runtime channel moment equals insertion of j block loops before closing
with the other half. This is the main weights-to-column algebraic identity. -/
theorem moment_is_closure [DecidableEq S] (basis : S → M)
    (pair : M →ₗ[K] M →ₗ[K] K) (norm left right : S → K)
    (channel : S → C) (eigen : C → K) (T : M →ₗ[K] M)
    (hdiag : ∀ s t, pair (basis s) (basis t) = if s=t then norm s else 0)
    (hloop : ∀ s, T (basis s) = eigen (channel s) • basis s) (j : ℕ) :
    moment channel norm left right eigen j =
      pair (combination basis left) (powerApply T j (combination basis right)) := by
  rw [power_combination basis channel eigen T hloop,
    diagonal_pairing basis pair norm left _ hdiag, moment_regroup]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- Applying the carried framing factor to every weight applies it exactly once
to the closed insertion. -/
theorem framed_moment (channel : S → C) (norm left right : S → K)
    (eigen : C → K) (j : ℕ) (framing : K) :
    (∑ c, (weights channel norm left right c * framing) * eigen c^j) =
      framing * moment channel norm left right eigen j := by
  unfold moment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

end
end JonesRec.SkeinUV.Gluing
#print axioms JonesRec.SkeinUV.Gluing.moment_is_closure
#print axioms JonesRec.SkeinUV.Gluing.framed_moment
