import JonesRec.Ore.Sys.SignedSourceBinding
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Bounded coefficient identities bind packed data to an actual source
polynomial after a multiplicative variable substitution and scalar clearing. -/
namespace JonesRec.Ore.Native
open Polynomial JonesRec.Ore.DCurv

theorem signedNatPoly_eq_scaled_shifted_source
    (plus minus : List ℕ) (source : List ℤ) (c a : ℤ)
    (h : ∀ i < max plus.length (max minus.length source.length),
      (plus.getD i 0 : ℤ) - (minus.getD i 0 : ℤ) =
        c * (source.getD i 0 * a ^ i)) :
    signedNatPoly plus minus = C c * (polyOfList source).comp (C a * X) := by
  ext i
  rw [coeff_signedNatPoly, Polynomial.coeff_C_mul, comp_C_mul_X_coeff,
    coeff_polyOfList]
  by_cases hi : i < max plus.length (max minus.length source.length)
  · exact h i hi
  · have hp : plus.length ≤ i := by omega
    have hm : minus.length ≤ i := by omega
    have hs : source.length ≤ i := by omega
    rw [List.getD_eq_default _ _ hp, List.getD_eq_default _ _ hm,
      List.getD_eq_default _ _ hs]
    ring

end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.signedNatPoly_eq_scaled_shifted_source
