import JonesRec.Holonomic.ExternalPower

/-! Restriction of polynomial coefficients from K[Q] to K[Q^M], using the
finite basis 1,Q,...,Q^(M-1). This avoids algebraic coefficient extensions. -/
namespace JonesRec.Holonomic.ExternalResidue
open MvPolynomial
variable {K : Type*} [Field K] {r : ℕ}

noncomputable def tail (e : Fin (r+1) →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => e j.succ)
@[simp] theorem tail_apply (e : Fin (r+1) →₀ ℕ) (j : Fin r) : tail e j = e j.succ := by simp [tail]

noncomputable def component (M : ℕ) (rho : Fin M) (p : MvPolynomial (Fin (r+1)) K) :
    MvPolynomial (Fin r) (Polynomial K) :=
  ∑ e ∈ p.support, if e 0 % M = rho.val then
    monomial (tail e) (Polynomial.monomial (e 0 / M) (p.coeff e)) else 0

theorem support_component (M : ℕ) (rho : Fin M) (p : MvPolynomial (Fin (r+1)) K)
    (e : Fin r →₀ ℕ) (he : e ∈ (component M rho p).support) :
    ∃ d ∈ p.support, e = tail d := by
  classical
  obtain ⟨d, hd, hde⟩ := Finset.mem_biUnion.mp (support_sum he)
  split_ifs at hde with h
  · exact ⟨d, hd, Finset.mem_singleton.mp (support_monomial_subset hde)⟩
  · simp at hde

theorem degree_component (M : ℕ) (rho : Fin M) (p : MvPolynomial (Fin (r+1)) K) (j : Fin r) :
    (component M rho p).degreeOf j ≤ p.degreeOf j.succ := by
  apply degreeOf_le_iff.mpr
  intro e he
  obtain ⟨d, hd, rfl⟩ := support_component M rho p e he
  simpa using le_degreeOf_of_mem_support j.succ hd

/-- Reconstruct total evaluation from the residue components. -/
theorem eval_components (M : ℕ) (hM : 0 < M) (p : MvPolynomial (Fin (r+1)) K)
    (x : K) (y : Fin r → K) :
    eval (Fin.cons x y) p = ∑ rho : Fin M, x ^ rho.val *
      eval₂ (Polynomial.evalRingHom (x^M)) y (component M rho p) := by
  classical
  simp only [component, eval₂_sum, Finset.mul_sum]
  rw [Finset.sum_comm, eval_eq']
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.sum_eq_single ⟨e 0 % M, Nat.mod_lt _ hM⟩]
  · simp only [Fin.val_mk, ite_true, eq_self_iff_true, eval₂_monomial, Polynomial.coe_evalRingHom,
      Polynomial.eval_monomial, tail, Finsupp.prod_fintype]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Finsupp.coe_equivFunOnFinite_symm]
    rw [Finsupp.prod_fintype _ _ (by intro i; simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    have hp : x ^ (e 0 % M) * (x^M)^(e 0/M) = x^(e 0) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    linear_combination -(p.coeff e * ∏ j : Fin r, y j ^ e j.succ) * hp
  · intro rho _ hrho
    rw [if_neg (fun h => hrho (Fin.ext h.symm))]
    simp
  · simp

end JonesRec.Holonomic.ExternalResidue
#print axioms JonesRec.Holonomic.ExternalResidue.eval_components
