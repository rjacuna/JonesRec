/-
# σ₂ to any power in one product

`BraidRep.sigma2` (skein/modjones.py) builds the dense braid generator as `σ₂ = U diag(t·g) Uᵀ diag(D)`: `U` the 6j
table, `t` the twist eigenvalues on the fusion channels, `g` and `D` the two families of norms.  Because
`Uᵀ diag(D) U diag(g) = 1` — the 6j inverse relation, which `JonesRec/SixJ.lean` derives from orthogonality — the
middle of a product collapses and `σ₂^r = U diag(tʳ·g) Uᵀ diag(D)`: a run of `r` equal crossings costs one matrix
product instead of `r`.  Proved here for every `r ≥ 1` over any commutative ring.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul

namespace JonesRec.SigmaPower

open Matrix

variable {B : Type*} [Fintype B] [DecidableEq B] {R : Type*} [CommRing R]

/-- The dense generator as the engine assembles it. -/
def sigma (U : Matrix B B R) (D g t : B → R) : Matrix B B R :=
  U * diagonal (fun e => t e * g e) * Uᵀ * diagonal D

/-- One step of the collapse: `(U diag(a) Uᵀ D) · σ₂ = U diag(a·t) Uᵀ D` under the inverse relation. -/
theorem sigma_step (U : Matrix B B R) (D g t : B → R) (hinv : Uᵀ * diagonal D * U * diagonal g = 1)
    (a : B → R) :
    U * diagonal a * Uᵀ * diagonal D * sigma U D g t = U * diagonal (fun e => a e * t e) * Uᵀ * diagonal D := by
  have hg : diagonal (fun e => t e * g e) = diagonal g * diagonal t := by
    rw [diagonal_mul_diagonal]; congr 1; funext e; ring
  unfold sigma
  rw [hg]
  calc U * diagonal a * Uᵀ * diagonal D * (U * (diagonal g * diagonal t) * Uᵀ * diagonal D)
      = U * diagonal a * (Uᵀ * diagonal D * U * diagonal g) * diagonal t * Uᵀ * diagonal D := by
        simp only [Matrix.mul_assoc]
    _ = U * (diagonal a * diagonal t) * Uᵀ * diagonal D := by
        rw [hinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun e => a e * t e) * Uᵀ * diagonal D := by rw [diagonal_mul_diagonal]

/-- **`σ₂^r` in one product**, for every `r ≥ 1`: raising the twist eigenvalues to the `r`-th power is all it takes. -/
theorem sigma_pow (U : Matrix B B R) (D g t : B → R) (hinv : Uᵀ * diagonal D * U * diagonal g = 1) :
    ∀ r : ℕ, sigma U D g t ^ (r + 1) = U * diagonal (fun e => t e ^ (r + 1) * g e) * Uᵀ * diagonal D
  | 0 => by simp [sigma]
  | r + 1 => by
    rw [pow_succ, sigma_pow U D g t hinv r, sigma_step U D g t hinv]
    have h : (fun e => t e ^ (r + 1) * g e * t e) = fun e => t e ^ (r + 1 + 1) * g e := by
      funext e; ring
    rw [h]

end JonesRec.SigmaPower

-- No `sorry`: these print only Lean's standard axioms.
#print axioms JonesRec.SigmaPower.sigma_step
#print axioms JonesRec.SigmaPower.sigma_pow
