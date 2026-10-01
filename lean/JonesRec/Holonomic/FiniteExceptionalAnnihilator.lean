import JonesRec.Holonomic.ProperTerm

/-! Exact all-index annihilation of finite exceptional sets by a nonzero
polynomial in Q. No division or evaluation of rational functions is used. -/
namespace JonesRec.Holonomic
open Polynomial
variable {K : Type*} [Field K]

noncomputable def exceptionalPolynomial (q : K) (S : Finset ℕ) : K[X] :=
  ∏ n ∈ S, (X - C (q^n))

theorem exceptionalPolynomial_monic (q : K) (S : Finset ℕ) :
    (exceptionalPolynomial q S).Monic := by
  exact monic_prod_of_monic _ _ (fun n _ => monic_X_sub_C (q^n))

theorem exceptionalPolynomial_ne_zero (q : K) (S : Finset ℕ) :
    exceptionalPolynomial q S ≠ 0 := (exceptionalPolynomial_monic q S).ne_zero

theorem exceptionalPolynomial_annihilates (q : K) (S : Finset ℕ) (F : ℕ → K)
    (hF : Function.support F ⊆ (S : Set ℕ)) (n : ℕ) :
    (exceptionalPolynomial q S).eval (q^n) * F n = 0 := by
  classical
  by_cases hn : n ∈ S
  · have hp : (exceptionalPolynomial q S).eval (q^n) = 0 := by
      simp only [exceptionalPolynomial, eval_prod]
      apply Finset.prod_eq_zero hn
      simp
    rw [hp, zero_mul]
  · have hz : F n = 0 := by
      by_contra h
      exact hn (hF h)
    rw [hz, mul_zero]

theorem exists_exceptional_annihilator (q : K) (F : ℕ → K)
    (hF : Function.HasFiniteSupport F) :
    ∃ p : K[X], p ≠ 0 ∧ ∀ n, p.eval (q^n) * F n = 0 := by
  classical
  refine ⟨exceptionalPolynomial q hF.toFinset, exceptionalPolynomial_ne_zero _ _, ?_⟩
  exact exceptionalPolynomial_annihilates q _ F (by simp)

end JonesRec.Holonomic

#print axioms JonesRec.Holonomic.exists_exceptional_annihilator
