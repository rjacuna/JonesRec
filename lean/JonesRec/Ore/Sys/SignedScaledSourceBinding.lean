import JonesRec.Ore.Sys.SignedSourceBinding

/-! Bounded coefficient checks for scalar aliases in signed packed identities.
This lemma does not infer any source polynomial or annihilation statement. -/
namespace JonesRec.Ore.Native
open Polynomial

theorem signedNatPoly_eq_scaled_signed
    (plus minus sourcePlus sourceMinus : List ℕ) (c : ℤ)
    (h : ∀ i < max plus.length (max minus.length (max sourcePlus.length sourceMinus.length)),
      (plus.getD i 0 : ℤ) - (minus.getD i 0 : ℤ) =
        c * ((sourcePlus.getD i 0 : ℤ) - (sourceMinus.getD i 0 : ℤ))) :
    signedNatPoly plus minus = C c * signedNatPoly sourcePlus sourceMinus := by
  ext i
  rw [coeff_signedNatPoly, Polynomial.coeff_C_mul, coeff_signedNatPoly]
  by_cases hi : i < max plus.length (max minus.length (max sourcePlus.length sourceMinus.length))
  · exact h i hi
  · have hp : plus.length ≤ i := by omega
    have hm : minus.length ≤ i := by omega
    have hs : sourcePlus.length ≤ i := by omega
    have ht : sourceMinus.length ≤ i := by omega
    rw [List.getD_eq_default _ _ hp, List.getD_eq_default _ _ hm,
      List.getD_eq_default _ _ hs, List.getD_eq_default _ _ ht]
    ring

end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.signedNatPoly_eq_scaled_signed
