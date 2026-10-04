import JonesRec.Ore.Sys.SignedSourceBinding
import JonesRec.Ore.Native.PolyMod

namespace JonesRec.Ore.Native
open Polynomial JonesRec.Ore.DCurv JonesRec.Ore.Sys

theorem polyL_eq_polyOfList (l : List ℤ) : polyL l = polyOfList l := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa only [polyL, polyOfList] using congrArg (fun p => C a + X * p) ih

theorem signedNatPoly_eq_power_source (plus minus : List ℕ) (source target : List ℤ)
    (v : ℕ) (hp : ppowL source v = target)
    (h : ∀ i < max plus.length (max minus.length target.length),
      (plus.getD i 0 : ℤ) - (minus.getD i 0 : ℤ) = target.getD i 0) :
    signedNatPoly plus minus = (polyOfList source) ^ v := by
  rw [signedNatPoly_eq_source plus minus target h, ← polyL_eq_polyOfList,
    ← hp, polyL_ppowL, polyL_eq_polyOfList]

end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.signedNatPoly_eq_power_source
