import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-! Simple-pole profile reconstruction from local evaluations and a residual
numerator degree bound. Quotient identities and the degree bound are premises;
the numerator reconstruction and rational evaluation identity are conclusions.
Mathlib.Algebra.Polynomial.PartialFractions supplies general decomposition
existence and uniqueness; this interface checks a supplied profile by local
values and the existing root-count uniqueness theorem. -/
namespace JonesRec.Recon.SimplePoleProfile
open Polynomial
open scoped BigOperators
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

noncomputable def numerator (D : K[X]) (c : K) (residue : ι → K)
    (quotient : ι → K[X]) : K[X] :=
  C c*D + ∑ j, C (residue j)*quotient j

omit [Fintype ι] [DecidableEq ι] in
theorem denominator_eval_root (D : K[X]) (root : ι → K) (quotient : ι → K[X])
    (hquot : ∀ j, (X-C (root j))*quotient j = D) (i : ι) :
    D.eval (root i) = 0 := by
  rw [← hquot i]
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem quotient_eval_self_eq_derivative (D : K[X]) (root : ι → K)
    (quotient : ι → K[X]) (hquot : ∀ j, (X-C (root j))*quotient j = D) (i : ι) :
    (quotient i).eval (root i) = D.derivative.eval (root i) := by
  have h := congrArg (fun p : K[X] => p.derivative.eval (root i)) (hquot i)
  simpa [derivative_mul] using h

omit [Fintype ι] [DecidableEq ι] in
theorem quotient_eval_other (D : K[X]) (root : ι → K) (quotient : ι → K[X])
    (hinj : Function.Injective root)
    (hquot : ∀ j, (X-C (root j))*quotient j = D)
    (hroot : ∀ i, D.eval (root i) = 0) {i j : ι} (hij : i ≠ j) :
    (quotient j).eval (root i) = 0 := by
  have he := congrArg (fun p : K[X] => p.eval (root i)) (hquot j)
  simp only [eval_mul, eval_sub, eval_X, eval_C, hroot] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (fun h => hij (hinj h)))

omit [DecidableEq ι] in
theorem numerator_eval_root (D : K[X]) (c : K) (residue : ι → K)
    (root : ι → K) (quotient : ι → K[X]) (hinj : Function.Injective root)
    (hquot : ∀ j, (X-C (root j))*quotient j = D)
    (hroot : ∀ i, D.eval (root i) = 0) (i : ι) :
    (numerator D c residue quotient).eval (root i) =
      residue i*(quotient i).eval (root i) := by
  simp only [numerator, eval_add, eval_mul, eval_C, hroot, mul_zero, zero_add, eval_finsetSum]
  apply Finset.sum_eq_single i
  · intro j _ hji
    rw [quotient_eval_other D root quotient hinj hquot hroot (Ne.symm hji), mul_zero]
  · simp

omit [DecidableEq ι] in
/-- Local residue equations and enough distinct roots determine the numerator.
The bound includes any top-degree cancellation needed by the proposed profile. -/
theorem reconstruction (P D : K[X]) (c : K) (residue : ι → K)
    (root : ι → K) (quotient : ι → K[X]) (hinj : Function.Injective root)
    (hquot : ∀ j, (X-C (root j))*quotient j = D)
    (hresidue : ∀ i, P.eval (root i) = residue i*(quotient i).eval (root i))
    (hdegree : (P-numerator D c residue quotient).natDegree < Fintype.card ι) :
    P = numerator D c residue quotient := by
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj _ hdegree
  intro i
  rw [eval_sub, numerator_eval_root D c residue root quotient hinj hquot
    (fun j => denominator_eval_root D root quotient hquot j), hresidue, sub_self]

omit [DecidableEq ι] in
/-- Evaluation is restricted to the actual regular domain, not extended through
poles by cancellation of rational expressions. -/
theorem eval_reconstruction (P D : K[X]) (c : K) (residue : ι → K)
    (root : ι → K) (quotient : ι → K[X]) (hinj : Function.Injective root)
    (hquot : ∀ j, (X-C (root j))*quotient j = D)
    (hresidue : ∀ i, P.eval (root i) = residue i*(quotient i).eval (root i))
    (hdegree : (P-numerator D c residue quotient).natDegree < Fintype.card ι)
    (x : K) (hD : D.eval x ≠ 0) :
    P.eval x / D.eval x = c + ∑ j, residue j/(x-root j) := by
  rw [reconstruction P D c residue root quotient hinj hquot hresidue hdegree]
  simp only [numerator, eval_add, eval_mul, eval_C, eval_finsetSum, add_div, Finset.sum_div]
  rw [mul_div_cancel_right₀ c hD]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have he := congrArg (fun p : K[X] => p.eval x) (hquot j)
  simp only [eval_mul, eval_sub, eval_X, eval_C] at he
  have hn : x-root j ≠ 0 := by
    intro hz
    apply hD
    rw [← he, hz, zero_mul]
  apply (div_eq_div_iff hD hn).2
  rw [← he]
  ring

/-- A single zero does not determine a degree-one residual. -/
theorem insufficient_roots_regression :
    (X : ℚ[X]).eval 0 = 0 ∧ (X : ℚ[X]) ≠ 0 ∧
      ¬ (X : ℚ[X]).natDegree < Fintype.card (Fin 1) := by simp

/-- The wrong residue fails the required local check even when the quotient is 1. -/
theorem wrong_residue_regression :
    (1 : ℚ[X]).eval 0 ≠ (2 : ℚ)*(1 : ℚ[X]).eval 0 := by norm_num

end JonesRec.Recon.SimplePoleProfile
