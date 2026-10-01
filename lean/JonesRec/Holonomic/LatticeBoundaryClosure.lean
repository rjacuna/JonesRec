import JonesRec.Holonomic.GeneratingLatticeSemantics

/-! The induction step after the lower-dimensional boundary sequences have
been proved recurrent. The boundary is retained in the generating field,
annihilated there, and only then specialized. This does not assume recurrence
or annihilation of the original multisum. -/
namespace JonesRec.Holonomic
open Polynomial
open scoped LaurentPolynomial
variable {K κ : Type*} [Field K] [Fintype κ]
noncomputable section

namespace PolynomialOreAction

theorem hasRecurrence_const_mul (q : K) (hq : q ≠ 0) (a : K)
    (f : ℕ → K) (hf : HasRecurrence q hq f) :
    HasRecurrence q hq (fun n => a * f n) := by
  obtain ⟨d,c,hc,hr⟩ := coefficients_of_hasRecurrence q hq f hf
  apply hasRecurrence_of_coefficients q hq c hc
  intro n
  have h : (∑ i, (c i).eval (q^n) * (a * f (n+i.val))) =
      a * ∑ i, (c i).eval (q^n) * f (n+i.val) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h, hr, mul_zero]

end PolynomialOreAction

/-- A genuinely derived local relation closes once the recurrence induction
has been discharged for its exact boundary generating sequences. Requiring
all additive weights lets the separating weight be chosen inside the proof. -/
theorem hasRecurrence_of_lattice_boundary
    (q : K) (hq : q ≠ 0) (r d : ℕ)
    (shift : κ → Index r) (hinj : Function.Injective shift)
    (c : Fin d → κ → K[X]) (hc : ∃ i l, c i l ≠ 0)
    (F : ℕ → AddMonoidAlgebra K (Index r))
    (B : ℕ → AddMonoidAlgebra K (Index r))
    (hlocal : ∀ n k, ∑ i, ∑ l, (c i l).eval (q^n) *
      (F (n+i.val)).coeff (k+shift l) = (B n).coeff k)
    (hboundary : ∀ ψ : Index r →+ ℤ,
      PolynomialOreAction.HasRecurrence (RatFunc.C q) (by simpa using hq)
        (fun n => rationalLaurent (latticePushforward ψ (B n)))) :
    PolynomialOreAction.HasRecurrence q hq
      (fun n => (F n).coeff.sum (fun _ a => a)) := by
  obtain ⟨ψ,L,p,hp,hr⟩ := exists_lattice_generating_field_relation r shift hinj c hc
    (fun n : ℕ => q^n) (fun n i => F (n+i.val)) B hlocal
  let T : ℕ → K[T;T⁻¹] := fun n => latticePushforward ψ (F n)
  have hrel : PolynomialOreAction.act (RatFunc.C q) (by simpa using hq)
      (PolynomialOreAction.ofCoefficients (RatFunc.C q) p)
      (fun n => rationalLaurent (T n)) =
      (fun n => rationalLaurent (LaurentPolynomial.T L * latticePushforward ψ (B n))) := by
    funext n
    rw [PolynomialOreAction.act_ofCoefficients]
    simpa only [RatFunc.algebraMap_C, map_pow, T] using hr n
  have hb : PolynomialOreAction.HasRecurrence (RatFunc.C q) (by simpa using hq)
      (fun n => rationalLaurent (LaurentPolynomial.T L * latticePushforward ψ (B n))) := by
    simpa only [map_mul] using PolynomialOreAction.hasRecurrence_const_mul
      (RatFunc.C q) (by simpa using hq)
      (rationalLaurent (LaurentPolynomial.T L)) _ (hboundary ψ)
  have hg := PolynomialOreAction.hasRecurrence_of_inhomogeneous
    (RatFunc.C q) (by simpa using hq) _
    (PolynomialOreAction.ofCoefficients_ne_zero (RatFunc.C q) p hp) _ _ hrel hb
  have hs := hasRecurrence_of_laurent_generating q hq T hg
  simpa only [T, laurent_eval_one_eq_sum, latticePushforward_sum] using hs

end
end JonesRec.Holonomic

#print axioms JonesRec.Holonomic.hasRecurrence_of_lattice_boundary
