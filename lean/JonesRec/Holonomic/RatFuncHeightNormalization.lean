import JonesRec.Holonomic.RatFuncHeight
import JonesRec.Holonomic.RatFuncRecurrenceWindow

/-! Reduction of a witnessed rational presentation preserves its height budget.
This connects presentation arithmetic to the explicit singularity cutoff. -/
namespace JonesRec.Holonomic.RatFuncHeight
open Polynomial
variable {K : Type*} [Field K]

theorem normalized_degrees {f : RatFunc K} {B : ℕ} (h : Bounded f B) :
    f.num.natDegree ≤ B ∧ f.denom.natDegree ≤ B := by
  obtain ⟨p, d, hd, hp, hD, he⟩ := h
  have hfrac : f = algebraMap K[X] (RatFunc K) p /
      algebraMap K[X] (RatFunc K) d := by
    apply (eq_div_iff (RatFunc.algebraMap_ne_zero hd)).mpr
    simpa only [mul_comm] using he
  have hden : f.denom ∣ d := (RatFunc.denom_dvd hd).mpr ⟨p, hfrac⟩
  refine ⟨?_, (Polynomial.natDegree_le_of_dvd hden hd).trans hD⟩
  by_cases hp0 : p = 0
  · have hf : f = 0 := by simp [hp0] at hfrac; exact hfrac
    simp [hf]
  · exact (Polynomial.natDegree_le_of_dvd ((RatFunc.num_dvd hp0).mpr
      ⟨d, hd, hfrac⟩) hp0).trans hp

theorem num_natDegree_le {f : RatFunc K} {B : ℕ} (h : Bounded f B) :
    f.num.natDegree ≤ B := (normalized_degrees h).1

theorem denom_natDegree_le {f : RatFunc K} {B : ℕ} (h : Bounded f B) :
    f.denom.natDegree ≤ B := (normalized_degrees h).2

theorem bounded_iff_intrinsic_le {f : RatFunc K} {B : ℕ} :
    Bounded f B ↔ intrinsic f ≤ B := by
  constructor
  · intro h
    exact max_le (num_natDegree_le h) (denom_natDegree_le h)
  · intro h
    exact mono (bounded_intrinsic f) h

theorem intDegree_bounds {f : RatFunc K} {B : ℕ} (h : Bounded f B) :
    -(B : ℤ) ≤ f.intDegree ∧ f.intDegree ≤ (B : ℤ) := by
  have hn := num_natDegree_le h
  have hd := denom_natDegree_le h
  simp only [RatFunc.intDegree]
  omega

end JonesRec.Holonomic.RatFuncHeight

namespace JonesRec.Holonomic.RatFuncRecurrenceWindow
open Polynomial

theorem coeffBounds_of_height (P : Polynomial F) (B : ℕ)
    (h : ∀ i ∈ P.support, RatFuncHeight.Bounded (P.coeff i) B) :
    CoeffBounds P B B := by
  intro i hi
  exact RatFuncHeight.normalized_degrees (h i hi)

theorem bounds_of_height_family (u : ℕ → F) (onset B order : ℕ)
    (a : ℕ → Polynomial F) (ha : ∃ i ≤ order, a i ≠ 0)
    (hb : ∀ i ≤ order, ∀ j ∈ (a i).support,
      RatFuncHeight.Bounded ((a i).coeff j) B)
    (hrec : ∀ n, onset ≤ n →
      ∑ i ∈ Finset.range (order + 1), (a i).eval (q ^ n) * u (n + i) = 0) :
    HasRecurrenceBounds u onset B B order := by
  apply bounds_of_nonzero_family u onset B B order a ha
  · intro i hi
    exact coeffBounds_of_height (a i) B (hb i hi)
  · exact hrec

/-- Finite rectangular coefficient certificates suffice: coefficients outside
this rectangle vanish, so they need no separate rational-height witnesses. -/
theorem coeffBounds_of_height_box (P : Polynomial F) (D B : ℕ)
    (hD : P.natDegree ≤ D)
    (hB : ∀ j : Fin (D + 1), RatFuncHeight.Bounded (P.coeff j.val) B) :
    CoeffBounds P B B := by
  apply coeffBounds_of_height P B
  intro j hj
  have hjD : j ≤ D := (Polynomial.le_natDegree_of_ne_zero
    (Polynomial.mem_support_iff.mp hj)).trans hD
  exact hB ⟨j, by omega⟩

#print axioms coeffBounds_of_height_box
#print axioms bounds_of_height_family
#print axioms RatFuncHeight.normalized_degrees
end JonesRec.Holonomic.RatFuncRecurrenceWindow
