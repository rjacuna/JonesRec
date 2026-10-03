import JonesRec.Holonomic.DominantExponentGuard

/-! Nonzero denominator certificates after an explicit index.
The comparison is checked at the first index; slope domination proves it
persists. This concerns coefficient denominators only, not annihilation. -/
namespace JonesRec.Holonomic.DominantExponentTailGuard
open Polynomial DominantExponentGuard

def checkFrom (first : ℕ) (lead : Term) (rest : List Term) : Bool :=
  decide (lead.2 ≠ 0) && rest.all (fun t =>
    decide (t.1.1 + first*t.1.2 < lead.1.1 + first*lead.1.2) &&
      decide (t.1.2 ≤ lead.1.2))

theorem exponent_lt_from {first n : ℕ} (hn : first ≤ n)
    (lead t : Term)
    (hfirst : t.1.1 + first*t.1.2 < lead.1.1 + first*lead.1.2)
    (hslope : t.1.2 ≤ lead.1.2) :
    t.1.1 + n*t.1.2 < lead.1.1 + n*lead.1.2 := by
  have hm := Nat.mul_le_mul_left (n-first) hslope
  have he : first + (n-first) = n := by omega
  have ht : t.1.1+n*t.1.2 = (t.1.1+first*t.1.2)+(n-first)*t.1.2 := by
    conv_lhs => rw [← he]
    ring
  have hl : lead.1.1+n*lead.1.2 = (lead.1.1+first*lead.1.2)+(n-first)*lead.1.2 := by
    conv_lhs => rw [← he]
    ring
  omega

theorem leading_coeff_of_separated (lead : Term) (rest : List Term) (n : ℕ)
    (h : ∀ t ∈ rest, t.1.1+n*t.1.2 < lead.1.1+n*lead.1.2) :
    (specialize n (lead::rest)).coeff (lead.1.1+n*lead.1.2) = (lead.2 : ℚ) := by
  have ht : (specialize n rest).coeff (lead.1.1+n*lead.1.2) = 0 := by
    induction rest with
    | nil => simp [specialize]
    | cons t rest ih =>
      have he : t.1.1+n*t.1.2 ≠ lead.1.1+n*lead.1.2 := (h t (by simp)).ne
      simp only [specialize, coeff_add, coeff_monomial, if_neg he]
      exact (zero_add _).trans (ih (fun s hs => h s (by simp [hs])))
  simp [specialize, ht]

theorem specialize_ne_zero_from (first : ℕ) (lead : Term) (rest : List Term)
    (h : checkFrom first lead rest = true) (n : ℕ) (hn : first ≤ n) :
    specialize n (lead::rest) ≠ 0 := by
  simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  intro hz
  have hh := leading_coeff_of_separated lead rest n (fun t ht =>
    exponent_lt_from hn lead t (h.2 t ht).1 (h.2 t ht).2)
  rw [hz, coeff_zero] at hh
  exact h.1 (by exact_mod_cast hh.symm)

theorem value_ne_zero_from {K : Type*} [CommRing K] [Algebra ℚ K]
    (v : K) (hv : Transcendental ℚ v) (first : ℕ) (lead : Term) (rest : List Term)
    (h : checkFrom first lead rest = true) (n : ℕ) (hn : first ≤ n) :
    value v (v^n) (lead::rest) ≠ 0 := by
  intro hz
  exact specialize_ne_zero_from first lead rest h n hn
    ((transcendental_iff.mp hv) _ (by simpa [aeval_specialize] using hz))

theorem ratFunc_value_ne_zero_from (first : ℕ) (lead : Term) (rest : List Term)
    (h : checkFrom first lead rest = true) (n : ℕ) (hn : first ≤ n) :
    value (RatFunc.X : RatFunc ℚ) (RatFunc.X^n) (lead::rest) ≠ 0 := by
  have hv : Transcendental ℚ (RatFunc.X : RatFunc ℚ) := by
    convert (RatFunc.transcendental_X (K := ℚ)) using 1
    exact Subsingleton.elim _ _
  exact value_ne_zero_from _ hv first lead rest h n hn

theorem shifted_example (n : ℕ) (hn : 3 ≤ n) :
    value (RatFunc.X : RatFunc ℚ) (RatFunc.X^n)
      [((0,1),1),((2,0),-1)] ≠ 0 :=
  ratFunc_value_ne_zero_from 3 _ _ (by decide) n hn

theorem collision_rejected : checkFrom 2 ((0,1),1) [((2,0),-1)] = false := by decide

#print axioms ratFunc_value_ne_zero_from
#print axioms shifted_example
end JonesRec.Holonomic.DominantExponentTailGuard
