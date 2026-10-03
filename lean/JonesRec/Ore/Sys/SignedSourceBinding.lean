import JonesRec.Ore.Sys.SignedPackedRelation

/-! Explicit coefficient bindings connect packed integer product certificates
to operator source lists. The arithmetic certificate itself supplies no such
binding. A bounded comparison suffices because all three lists vanish beyond
their lengths. -/
namespace JonesRec.Ore.Native
open Polynomial JonesRec.Ore.DCurv

lemma coeff_signedNatPoly (plus minus : List ℕ) (i : ℕ) :
    (signedNatPoly plus minus).coeff i =
      (plus.getD i 0 : ℤ) - (minus.getD i 0 : ℤ) := by
  simp [signedNatPoly, liftedNatPoly, JonesRec.Ore.PackedNat.coeff_poly,
    Polynomial.coeff_map]

theorem signedNatPoly_eq_source (plus minus : List ℕ) (source : List ℤ)
    (h : ∀ i < max plus.length (max minus.length source.length),
      (plus.getD i 0 : ℤ) - (minus.getD i 0 : ℤ) = source.getD i 0) :
    signedNatPoly plus minus = polyOfList source := by
  ext i
  rw [coeff_signedNatPoly, coeff_polyOfList]
  by_cases hi : i < max plus.length (max minus.length source.length)
  · exact h i hi
  · have hp : plus.length ≤ i := by omega
    have hm : minus.length ≤ i := by omega
    have hs : source.length ≤ i := by omega
    rw [List.getD_eq_default _ _ hp, List.getD_eq_default _ _ hm,
      List.getD_eq_default _ _ hs]
    norm_num

end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.coeff_signedNatPoly
#print axioms JonesRec.Ore.Native.signedNatPoly_eq_source
