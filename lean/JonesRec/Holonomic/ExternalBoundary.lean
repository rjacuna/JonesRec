import JonesRec.Holonomic.ProperNumeratorEnvelope
import JonesRec.Holonomic.ProperEnvelopeBudget
import JonesRec.Holonomic.FiniteExceptionalAnnihilator

/-! Boundary atoms with zero internal slopes either disappear (constant
atoms) or affect only finitely many external indices. -/
namespace JonesRec.Holonomic
variable {K : Type*} [Field K] {r : ℕ}

theorem AffineIndex.eval_external_only (a : AffineIndex (r+1))
    (hi : ∀ j : Fin r, a.coeff j.succ = 0) (n : ℤ) (k : Index r) :
    a.eval (Fin.cons n k) = a.constant + a.coeff 0 * n := by
  simp [AffineIndex.eval, AffineIndex.linear, Fin.sum_univ_succ, hi]

theorem constant_atom_defect_zero (v : K) (a : AffineIndex r)
    (ha : ∀ j, a.coeff j = 0) (bound : Fin r → ℕ) (n s : Index r) :
    numeratorDefect v (a.eval n) (a.shiftLower bound) (a.linear s) = 0 := by
  simp [AffineIndex.shiftLower, AffineIndex.linear, ha, numeratorDefect,
    factorialMultiplier]

theorem external_defect_finiteSupport (v : K) (c slope lower offset : ℤ)
    (hs : slope ≠ 0) (hl : lower ≤ offset) :
    Function.HasFiniteSupport
      (fun n : ℕ => numeratorDefect v (c+slope*(n:ℤ)) lower offset) := by
  apply (numeratorDefect_finiteSupport v lower offset hl).fun_comp_of_injective
  intro n m h
  change c+slope*(n:ℤ) = c+slope*(m:ℤ) at h
  have he : slope*(n:ℤ) = slope*(m:ℤ) := by omega
  have he' := mul_left_cancel₀ hs he
  exact_mod_cast he'

/-- A conservative computable bound on the exceptional external indices. -/
theorem external_defect_index_bound (v : K) (c slope lower offset : ℤ)
    (hs : slope ≠ 0) (hl : lower ≤ offset) (n : ℕ)
    (hn : numeratorDefect v (c+slope*(n:ℤ)) lower offset ≠ 0) :
    n ≤ c.natAbs + lower.natAbs + offset.natAbs := by
  have hb := numeratorDefect_support v _ lower offset hl hn
  have hm : |c+slope*(n:ℤ)| ≤ |lower|+|offset| := by
    apply abs_le.mpr
    have h1 := le_abs_self lower
    have h2 := le_abs_self offset
    have h3 := neg_abs_le lower
    have h4 := neg_abs_le offset
    constructor <;> omega
  have ht := abs_sub (c+slope*(n:ℤ)) c
  have he : c+slope*(n:ℤ)-c = slope*(n:ℤ) := by ring
  rw [he, abs_mul, abs_of_nonneg (Int.natCast_nonneg n)] at ht
  have hs' : 1 ≤ |slope| := by
    have := abs_pos.mpr hs
    omega
  have hres : (n:ℤ) ≤ |c|+|lower|+|offset| := by nlinarith
  simp only [← Int.natCast_natAbs] at hres
  exact_mod_cast hres

/-- The same finite exceptional set works for every internal lattice point.
This is what permits order-zero annihilation after summing the other factors. -/
theorem external_atom_defect_exceptions (v : K) (a : AffineIndex (r+1))
    (hi : ∀ j : Fin r, a.coeff j.succ = 0) (he : a.coeff 0 ≠ 0)
    (lower offset : ℤ) (hl : lower ≤ offset) :
    ∃ S : Finset ℕ, ∀ n : ℕ, n ∉ S → ∀ k : Index r,
      numeratorDefect v (a.eval (Fin.cons (n:ℤ) k)) lower offset = 0 := by
  classical
  refine ⟨Finset.range (a.constant.natAbs+lower.natAbs+offset.natAbs+1), ?_⟩
  intro n hn k
  rw [a.eval_external_only hi]
  by_contra hz
  exact hn (Finset.mem_range.mpr (by
    have hb := external_defect_index_bound v a.constant (a.coeff 0) lower offset he hl n hz
    omega))

/-- External-only boundary atoms admit an explicit nonzero order-zero
annihilator after summation, regardless of the remaining weight. -/
theorem external_atom_boundary_annihilator (q v : K) (a : AffineIndex (r+1))
    (hi : ∀ j : Fin r, a.coeff j.succ = 0) (he : a.coeff 0 ≠ 0)
    (lower offset : ℤ) (hl : lower ≤ offset) (w : ℕ → Index r → K) :
    ∃ p : Polynomial K, p ≠ 0 ∧ ∀ n : ℕ, p.eval (q^n) *
      (∑ᶠ k : Index r, w n k *
        numeratorDefect v (a.eval (Fin.cons (n:ℤ) k)) lower offset) = 0 := by
  classical
  obtain ⟨S,hS⟩ := external_atom_defect_exceptions v a hi he lower offset hl
  refine ⟨exceptionalPolynomial q S, exceptionalPolynomial_ne_zero q S, ?_⟩
  apply exceptionalPolynomial_annihilates
  intro n hn
  by_contra hout
  apply hn
  have hz := hS n hout
  simp [hz]

end JonesRec.Holonomic

#print axioms JonesRec.Holonomic.constant_atom_defect_zero
#print axioms JonesRec.Holonomic.external_atom_defect_exceptions
#print axioms JonesRec.Holonomic.external_atom_boundary_annihilator
