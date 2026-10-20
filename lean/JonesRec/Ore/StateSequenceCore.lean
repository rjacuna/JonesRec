import Mathlib.LinearAlgebra.Matrix.DotProduct
import Lean.Elab.Tactic.Omega

/-! Constructive finite-state sequence descriptions and scalar recurrences.
The source is a transition system, not an assumed scalar annihilator. -/
namespace JonesRec.Ore.StateSequence
open Matrix
variable {K : Type*} [Field K] {n : ℕ}

def state (M : ℕ → Matrix (Fin n) (Fin n) K) (v₀ : Fin n → K) : ℕ → Fin n → K
  | 0 => v₀
  | N + 1 => M N *ᵥ state M v₀ N

def output (M : ℕ → Matrix (Fin n) (Fin n) K) (v₀ : Fin n → K)
    (c : ℕ → Fin n → K) (N : ℕ) : K := c N ⬝ᵥ state M v₀ N

/-- Shifted readout rows represent the shifted output. -/
theorem row_represents (M : ℕ → Matrix (Fin n) (Fin n) K) (v₀ : Fin n → K)
    (c : ℕ → Fin n → K) (rows : ℕ → ℕ → Fin n → K) (r : ℕ)
    (hzero : ∀ N, rows 0 N = c N)
    (hstep : ∀ i < r, ∀ N, (rows i (N + 1)) ᵥ* M N = rows (i + 1) N) :
    ∀ i, i ≤ r → ∀ N, rows i N ⬝ᵥ state M v₀ N = output M v₀ c (N + i) := by
  intro i hi
  induction i with
  | zero => intro N; simp [hzero, output]
  | succ i ih =>
    intro N
    rw [← hstep i (by omega) N, ← dotProduct_mulVec]
    change rows i (N + 1) ⬝ᵥ state M v₀ (N + 1) = _
    rw [ih (by omega)]
    congr 1 <;> omega

/-- A checked linear dependence of shifted rows is a scalar recurrence. -/
theorem recurrence (M : ℕ → Matrix (Fin n) (Fin n) K) (v₀ : Fin n → K)
    (c : ℕ → Fin n → K) (rows : ℕ → ℕ → Fin n → K) (r : ℕ)
    (a : ℕ → ℕ → K)
    (hzero : ∀ N, rows 0 N = c N)
    (hstep : ∀ i < r, ∀ N, (rows i (N + 1)) ᵥ* M N = rows (i + 1) N)
    (hrel : ∀ N, ∑ i ∈ Finset.range (r + 1), a i N • rows i N = 0) :
    ∀ N, ∑ i ∈ Finset.range (r + 1), a i N * output M v₀ c (N + i) = 0 := by
  intro N
  have h := congrArg (fun row => row ⬝ᵥ state M v₀ N) (hrel N)
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi := Finset.mem_range.mp hi
  rw [row_represents M v₀ c rows r hzero hstep i (by omega) N]

#print axioms recurrence
end JonesRec.Ore.StateSequence
