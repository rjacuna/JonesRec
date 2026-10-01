import JonesRec.Ore.ZeroWindow

/-! # A symbolic-q singularity bound

Normalise a Laurent coefficient by a nonzero power of q first. Its sparse
support is then (q exponent, Q exponent) in Nat × Nat. If all q exponents
are less than N, evaluating Q at q^N keeps the monomials distinct.
-/
namespace JonesRec.Ore
open Polynomial

/-- Uniqueness of base-N digits, with an unbounded high digit. -/
theorem window_exponent_injective {N : ℕ} {u v : ℕ × ℕ}
    (hu : u.1 < N) (hv : v.1 < N)
    (h : u.1 + N * u.2 = v.1 + N * v.2) : u = v := by
  have he : u.1 = v.1 := by
    have hh := congrArg (fun t => t % N) h
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using hh
  have hj : u.2 = v.2 := by
    have hm : N * u.2 = N * v.2 := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) hm
  exact Prod.ext he hj

/-- One nonzero coefficient survives symbolic evaluation past the bound. -/
theorem sparse_eval_ne_zero {K : Type*} [CommRing K]
    (s : Finset (ℕ × ℕ)) (c : (ℕ × ℕ) → K) (N : ℕ)
    (hbound : ∀ t ∈ s, t.1 < N) (w : ℕ × ℕ) (hw : w ∈ s) (hc : c w ≠ 0) :
    (∑ t ∈ s, monomial (t.1 + N * t.2) (c t) : K[X]) ≠ 0 := by
  intro hz
  have hcoeff := congrArg (fun p : K[X] => p.coeff (w.1 + N * w.2)) hz
  have heq : (∑ t ∈ s, monomial (t.1 + N * t.2) (c t) : K[X]).coeff
      (w.1 + N * w.2) = c w := by
    rw [finsetSum_coeff]
    rw [Finset.sum_eq_single w]
    · simp
    · intro t ht htw
      rw [coeff_monomial, if_neg]
      exact fun h => htw (window_exponent_injective (hbound t ht) (hbound w hw) h)
    · exact fun h => (h hw).elim
  exact hc (by simpa [heq] using hcoeff)

/-- The polynomial separation criterion interpreted in ℚ(q). -/
theorem sparse_rat_eval_ne_zero
    (s : Finset (ℕ × ℕ)) (c : (ℕ × ℕ) → ℚ) (N : ℕ)
    (hbound : ∀ t ∈ s, t.1 < N) (w : ℕ × ℕ) (hw : w ∈ s) (hc : c w ≠ 0) :
    (∑ t ∈ s, RatFunc.C (c t) * (RatFunc.X : RatFunc ℚ) ^ t.1 *
      ((RatFunc.X : RatFunc ℚ) ^ N) ^ t.2) ≠ 0 := by
  have h := RatFunc.algebraMap_ne_zero (sparse_eval_ne_zero s c N hbound w hw hc)
  simpa only [map_sum, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
    RatFunc.algebraMap_C, RatFunc.algebraMap_X, pow_add, pow_mul, mul_assoc] using h

end JonesRec.Ore
