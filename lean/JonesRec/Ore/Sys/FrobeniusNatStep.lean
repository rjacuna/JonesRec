import JonesRec.Ore.Sys.FrobeniusSparse
import JonesRec.Ore.Sys.FrobeniusPacked

/-! Keep simplification abstract in the coefficient lists. Actual quotient
lists can have ten thousand entries; simplifying their concrete mapped
polynomials at each Frobenius step needlessly traverses the list expressions. -/
namespace JonesRec.Ore.Native
open Polynomial JonesRec.Ore.Sys

theorem sparse_mod_of_nat_integer_identity {p : ℕ}
    (a f b quotient plus minus : List ℕ)
    (h : Polynomial.expand ℤ p (liftedNatPoly a) =
      liftedNatPoly quotient * liftedNatPoly f + liftedNatPoly b +
        C (p : ℤ) * (liftedNatPoly plus - liftedNatPoly minus)) :
    Polynomial.expand (ZMod p) p (polyL (a.map (Nat.cast : ℕ → ZMod p))) =
      polyL (quotient.map (Nat.cast : ℕ → ZMod p)) *
        polyL (f.map (Nat.cast : ℕ → ZMod p)) +
      polyL (b.map (Nat.cast : ℕ → ZMod p)) := by
  have hmod := expand_mod_of_integer_identity (p := p)
    (liftedNatPoly a) (liftedNatPoly f) (liftedNatPoly b)
    (liftedNatPoly quotient) (liftedNatPoly plus - liftedNatPoly minus) h
  simpa only [liftedNatPoly_mod] using hmod

end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.sparse_mod_of_nat_integer_identity
