import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Algebra.Equiv

/-! Reuse Mathlib interpolation and polynomial functional calculus for the
second local loop conjugacy. The actual colored twists and braid relation
must be supplied by the existing TL proofs; no candidate loop relation is
an input to this algebraic transport. -/
namespace JonesRec.Skein
open Polynomial
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Reidemeister III implies the two genuine conjugated braid generators
coincide, with the inverse side explicitly retained. -/
theorem braid_generator_conjugacy (e₁ e₂ : M ≃ₗ[K] M)
    (hbraid : ∀ x, e₁ (e₂ (e₁ x)) = e₂ (e₁ (e₂ x))) :
    (e₁.conjAlgEquiv K) e₂.toLinearMap =
      (e₂.symm.conjAlgEquiv K) e₁.toLinearMap := by
  ext x
  change e₁ (e₂ (e₁.symm x)) = e₂.symm (e₁ (e₂ x))
  apply e₂.injective
  rw [e₂.apply_symm_apply, ← hbraid, e₁.apply_symm_apply]

/-- Every common polynomial function of the two crossings inherits the
same conjugacy. This is the needed dual-loop mechanism. -/
theorem braid_polynomial_conjugacy (e₁ e₂ : M ≃ₗ[K] M)
    (hbraid : ∀ x, e₁ (e₂ (e₁ x)) = e₂ (e₁ (e₂ x))) (p : K[X]) :
    (e₁.conjAlgEquiv K) (aeval e₂.toLinearMap p) =
      (e₂.symm.conjAlgEquiv K) (aeval e₁.toLinearMap p) := by
  rw [← aeval_algHom_apply, ← aeval_algHom_apply,
    braid_generator_conjugacy e₁ e₂ hbraid]

/-- Existing Mathlib interpolation supplies a common polynomial for the
independently known loop spectrum and distinct crossing eigenvalues. -/
theorem loop_spectrum_polynomial {ι : Type*} [Finite ι]
    (t β : ι → K) (ht : Function.Injective t) :
    ∃ p : K[X], ∀ i, p.eval (t i) = β i := by
  apply (Polynomial.exists_eval_eq_iff t β).mpr
  intro i j h
  rw [ht h]

/-- On an actual crossing eigenvector, the interpolated polynomial gives
its independently proved loop eigenvalue. No nonzero-vector premise needed. -/
theorem polynomial_loop_eigenvector {ι : Type*} (t β : ι → K) (p : K[X])
    (hp : ∀ i, p.eval (t i) = β i) (f : Module.End K M)
    (w : ι → M) (hf : ∀ i, f (w i) = t i • w i) (i : ι) :
    aeval f p (w i) = β i • w i := by
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul (hf i), hp]

#print axioms braid_polynomial_conjugacy
#print axioms polynomial_loop_eigenvector
end JonesRec.Skein
