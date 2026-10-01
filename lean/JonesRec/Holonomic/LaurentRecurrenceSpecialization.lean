import JonesRec.Holonomic.GeneratingDenominators
import JonesRec.Holonomic.ShiftGenerating
import JonesRec.Holonomic.ResidueRecurrence
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! Specialize a rational-function recurrence for finite Laurent generating
sources only after clearing denominators and uniform Taylor extraction. -/
namespace JonesRec.Holonomic
open Polynomial
open scoped LaurentPolynomial
variable {K ι α : Type*} [Field K] [Fintype ι]
noncomputable section

def rationalLaurent : K[T;T⁻¹] →+* RatFunc K :=
  LaurentPolynomial.eval₂ (algebraMap K (RatFunc K))
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

theorem rationalLaurent_toLaurent (p : K[X]) :
    rationalLaurent (Polynomial.toLaurent p) = algebraMap K[X] (RatFunc K) p := by
  simpa [rationalLaurent, Polynomial.aeval_def] using
    RatFunc.aeval_X_left_eq_algebraMap p

/-- The conclusion has a nonzero coefficient family even when every naive
coefficient evaluation at the generating variable one vanishes or has a pole. -/
theorem exists_specialized_laurent_relation
    (p : ι → (RatFunc K)[X]) (hp : ∃ i, p i ≠ 0) (u : α → K)
    (T : α → ι → K[T;T⁻¹])
    (hrel : ∀ n, ∑ i,
      (p i).eval ((algebraMap K[X] (RatFunc K)) (C (u n))) * rationalLaurent (T n i) = 0) :
    ∃ c : ι → K[X], (∃ i, c i ≠ 0) ∧ ∀ n, ∑ i,
      (c i).eval (u n) * LaurentPolynomial.eval₂ (RingHom.id K) 1 (T n i) = 0 := by
  classical
  choose M F hF using fun n => exists_common_polynomial_sources (T n)
  have hmap : ∀ n i, (algebraMap K[X] (RatFunc K)) (F n i) =
      rationalLaurent (T n i) * rationalLaurent (LaurentPolynomial.T (M n : ℤ)) := by
    intro n i
    rw [← rationalLaurent_toLaurent, hF, map_mul]
  have hpoly : ∀ n, ∑ i,
      (p i).eval ((algebraMap K[X] (RatFunc K)) (C (u n))) *
        (algebraMap K[X] (RatFunc K)) (F n i) = 0 := by
    intro n
    simp_rw [hmap, ← mul_assoc]
    rw [← Finset.sum_mul, hrel, zero_mul]
  obtain ⟨c,hc,hcF⟩ := exists_specialized_rational_generating_relation p hp u F hpoly
  refine ⟨c,hc,?_⟩
  intro n
  have hev : ∀ i, (F n i).eval 1 = LaurentPolynomial.eval₂ (RingHom.id K) 1 (T n i) :=
    fun i => polynomial_source_eval_one (T n i) (F n i) (M n) (hF n i)
  simpa only [hev] using hcF n

/-- A recurrence over the generating-variable field descends to a recurrence
for the total finite-source sum. This is the final step after boundary
annihilation, not an assumption that the sum already has a recurrence. -/
theorem hasRecurrence_of_laurent_generating (q : K) (hq : q ≠ 0)
    (T : ℕ → K[T;T⁻¹])
    (h : PolynomialOreAction.HasRecurrence (RatFunc.C q) (by simpa using hq)
      (fun n => rationalLaurent (T n))) :
    PolynomialOreAction.HasRecurrence q hq
      (fun n => LaurentPolynomial.eval₂ (RingHom.id K) 1 (T n)) := by
  obtain ⟨d,p,hp,hr⟩ := PolynomialOreAction.coefficients_of_hasRecurrence
    (RatFunc.C q) (by simpa using hq) _ h
  obtain ⟨c,hc,hrel⟩ := exists_specialized_laurent_relation p hp
    (fun n : ℕ => q^n) (fun n i => T (n+i.val))
    (by intro n; simpa only [RatFunc.algebraMap_C, map_pow] using hr n)
  exact PolynomialOreAction.hasRecurrence_of_coefficients q hq c hc _ hrel

end
end JonesRec.Holonomic

#print axioms JonesRec.Holonomic.exists_specialized_laurent_relation
#print axioms JonesRec.Holonomic.hasRecurrence_of_laurent_generating
