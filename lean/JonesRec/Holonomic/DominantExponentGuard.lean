import Mathlib

/-! A unique leading exponent certifies a denominator at a transcendental
parameter. Root-of-unity exclusion alone would not justify this criterion. -/
namespace JonesRec.Holonomic.DominantExponentGuard
open Polynomial
abbrev Term := (ℕ × ℕ) × ℤ

def check (lead : Term) (rest : List Term) : Bool :=
  decide (lead.2 ≠ 0) && rest.all (fun t =>
    decide (t.1.1 < lead.1.1) && decide (t.1.2 ≤ lead.1.2))

noncomputable def specialize (n : ℕ) : List Term → ℚ[X]
  | [] => 0
  | t :: rest => monomial (t.1.1+n*t.1.2) (t.2 : ℚ) + specialize n rest

def value {K : Type*} [CommRing K] (v N : K) : List Term → K
  | [] => 0
  | t :: rest => (t.2 : K)*v^t.1.1*N^t.1.2 + value v N rest

theorem leading_coeff (lead : Term) (rest : List Term) (n : ℕ)
    (h : ∀ t ∈ rest, t.1.1 < lead.1.1 ∧ t.1.2 ≤ lead.1.2) :
    (specialize n (lead::rest)).coeff (lead.1.1+n*lead.1.2) = (lead.2 : ℚ) := by
  have ht : (specialize n rest).coeff (lead.1.1+n*lead.1.2) = 0 := by
    induction rest with
    | nil => simp [specialize]
    | cons t rest ih =>
      have hh := h t (by simp)
      have hm := Nat.mul_le_mul_left n hh.2
      have he : t.1.1+n*t.1.2 ≠ lead.1.1+n*lead.1.2 := by omega
      simp only [specialize, coeff_add, coeff_monomial, if_neg he]
      exact (zero_add _).trans (ih (fun s hs => h s (by simp [hs])))
  simp [specialize, ht]

theorem specialize_ne_zero (lead : Term) (rest : List Term) (n : ℕ)
    (h : check lead rest = true) : specialize n (lead::rest) ≠ 0 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  intro hz
  have hh := leading_coeff lead rest n h.2
  rw [hz, coeff_zero] at hh
  exact h.1 (by exact_mod_cast hh.symm)

theorem aeval_specialize {K : Type*} [CommRing K] [Algebra ℚ K]
    (v : K) (n : ℕ) (terms : List Term) :
    aeval v (specialize n terms) = value v (v^n) terms := by
  induction terms with
  | nil => simp [specialize, value]
  | cons t rest ih =>
    simp [specialize, value, ih, pow_add, pow_mul, mul_assoc]

theorem value_ne_zero {K : Type*} [CommRing K] [Algebra ℚ K]
    (v : K) (hv : Transcendental ℚ v) (lead : Term) (rest : List Term)
    (h : check lead rest = true) (n : ℕ) : value v (v^n) (lead::rest) ≠ 0 := by
  intro hz
  exact specialize_ne_zero lead rest n h
    ((transcendental_iff.mp hv) _ (by simpa [aeval_specialize] using hz))

theorem ratFunc_value_ne_zero (lead : Term) (rest : List Term)
    (h : check lead rest = true) (n : ℕ) :
    value (RatFunc.X : RatFunc ℚ) (RatFunc.X^n) (lead::rest) ≠ 0 := by
  have hv : Transcendental ℚ (RatFunc.X : RatFunc ℚ) := by
    convert (RatFunc.transcendental_X (K := ℚ)) using 1
    exact Subsingleton.elim _ _
  exact value_ne_zero _ hv lead rest h n

end JonesRec.Holonomic.DominantExponentGuard
