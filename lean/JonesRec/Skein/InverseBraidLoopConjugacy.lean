import JonesRec.Skein.BraidLoopConjugacy

/-! The other mixed conjugacy follows from the same actual braid relation.
It uses the common polynomial of the original positive crossings, not a
new or assumed spectrum for negative crossings. -/
namespace JonesRec.Skein
open Polynomial
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

theorem inverse_braid_generator_conjugacy (e₁ e₂ : M ≃ₗ[K] M)
    (hbraid : ∀ x, e₁ (e₂ (e₁ x)) = e₂ (e₁ (e₂ x))) :
    (e₁.symm.conjAlgEquiv K) e₂.toLinearMap =
      (e₂.conjAlgEquiv K) e₁.toLinearMap := by
  ext x
  change e₁.symm (e₂ (e₁ x)) = e₂ (e₁ (e₂.symm x))
  apply e₁.injective
  rw [e₁.apply_symm_apply, hbraid, e₂.apply_symm_apply]

theorem inverse_braid_polynomial_conjugacy (e₁ e₂ : M ≃ₗ[K] M)
    (hbraid : ∀ x, e₁ (e₂ (e₁ x)) = e₂ (e₁ (e₂ x))) (p : K[X]) :
    (e₁.symm.conjAlgEquiv K) (aeval e₂.toLinearMap p) =
      (e₂.conjAlgEquiv K) (aeval e₁.toLinearMap p) := by
  rw [← aeval_algHom_apply, ← aeval_algHom_apply,
    inverse_braid_generator_conjugacy e₁ e₂ hbraid]

#print axioms inverse_braid_polynomial_conjugacy
end JonesRec.Skein
