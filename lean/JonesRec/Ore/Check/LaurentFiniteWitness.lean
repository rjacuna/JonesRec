import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic

/-! A finite-field nonzero witness for an integer Laurent polynomial at
q=2 also proves nonzero over the rationals. This uses Laurent denominator
clearing, not a ring homomorphism from Q to a positive-characteristic field.
No coefficient height bound or reconstruction claim is needed. -/
namespace JonesRec.Ore.Check
open LaurentPolynomial

theorem eval_two_zero_of_rat_zero {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (f : LaurentPolynomial ℤ)
    (h : LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
      (Units.mk0 (2 : ℚ) (by norm_num)) f = 0) :
    LaurentPolynomial.eval₂ (Int.castRingHom K) (Units.mk0 (2 : K) h2) f = 0 := by
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow f
  have hq := congrArg
    (LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
      (Units.mk0 (2 : ℚ) (by norm_num))) hp
  rw [LaurentPolynomial.eval₂_toLaurent, map_mul,
    LaurentPolynomial.eval₂_T_n, h, zero_mul] at hq
  have hi : p.eval (2 : ℤ) = 0 := by
    apply (Int.castRingHom ℚ).injective_int
    simpa only [Units.val_mk0, Polynomial.eval₂_at_ofNat, map_zero] using hq
  have hk := congrArg
    (LaurentPolynomial.eval₂ (Int.castRingHom K) (Units.mk0 (2 : K) h2)) hp
  rw [LaurentPolynomial.eval₂_toLaurent, map_mul,
    LaurentPolynomial.eval₂_T_n] at hk
  have he : Polynomial.eval₂ (Int.castRingHom K) (2 : K) p = 0 := by
    simpa only [Polynomial.eval₂_at_ofNat, map_zero] using
      congrArg (Int.castRingHom K) hi
  have hm : LaurentPolynomial.eval₂ (Int.castRingHom K)
      (Units.mk0 (2 : K) h2) f * (2 : K)^n = 0 := by
    simpa only [Units.val_mk0, he] using hk.symm
  exact (mul_eq_zero.mp hm).resolve_right (pow_ne_zero n h2)

theorem eval_two_rat_ne_zero_of_field_ne_zero {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (f : LaurentPolynomial ℤ)
    (h : LaurentPolynomial.eval₂ (Int.castRingHom K)
      (Units.mk0 (2 : K) h2) f ≠ 0) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
      (Units.mk0 (2 : ℚ) (by norm_num)) f ≠ 0 := by
  intro hz
  exact h (eval_two_zero_of_rat_zero h2 f hz)

#print axioms eval_two_rat_ne_zero_of_field_ne_zero
end JonesRec.Ore.Check
