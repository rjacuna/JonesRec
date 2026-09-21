/-
# The 6j inverse relation in the form the power collapse needs

`JonesRec/SixJ.lean` proves `(Σ_e F y e · normE e · F y' e) · D y' = δ_{y y'}` from orthogonality and the change of
basis.  As matrices that is `F diag(normE) Fᵀ diag(D) = 1`.  `SigmaPower.sigma_pow` needs the other order,
`Fᵀ diag(D) F diag(normE) = 1`; for a square table — the Markov closure's tables index rows and columns by the same
channels — a one-sided inverse is two-sided, and that is all there is to it.
-/
import JonesRec.SixJ
import JonesRec.Engine.SigmaPower

namespace JonesRec

open Matrix

variable {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype Y] [DecidableEq Y]

/-- The 6j inverse relation as the matrix identity `SigmaPower.sigma_pow` takes as its hypothesis. -/
theorem sixj_inverse_matrix (d : Recoupling K V Y Y) (D : Y → K) (hD : ∀ y, d.normY y * D y = 1) :
    (Matrix.of d.F)ᵀ * diagonal D * Matrix.of d.F * diagonal d.normE = 1 := by
  have h1 : Matrix.of d.F * diagonal d.normE * (Matrix.of d.F)ᵀ * diagonal D = 1 := by
    ext y y'
    have := sixj_inverse d D hD y y'
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply]
    exact this
  have h2 : (Matrix.of d.F * diagonal d.normE) * ((Matrix.of d.F)ᵀ * diagonal D) = 1 := by
    rw [← h1]; simp only [Matrix.mul_assoc]
  have h3 := mul_eq_one_comm.1 h2
  simpa only [Matrix.mul_assoc] using h3

/-- **σ₂ to any power, from the recoupling axioms**: the collapse of `SigmaPower.sigma_pow` holds for the generator
built from any square recoupling, with `D` the reciprocal of the `y`-norms. -/
theorem sigma_pow_of_recoupling (d : Recoupling K V Y Y) (D : Y → K) (hD : ∀ y, d.normY y * D y = 1)
    (t : Y → K) (r : ℕ) :
    SigmaPower.sigma (Matrix.of d.F) D d.normE t ^ (r + 1)
      = Matrix.of d.F * diagonal (fun e => t e ^ (r + 1) * d.normE e) * (Matrix.of d.F)ᵀ * diagonal D :=
  SigmaPower.sigma_pow _ _ _ _ (sixj_inverse_matrix d D hD) r

end JonesRec

-- No `sorry`: these print only Lean's standard axioms.
#print axioms JonesRec.sixj_inverse_matrix
#print axioms JonesRec.sigma_pow_of_recoupling
