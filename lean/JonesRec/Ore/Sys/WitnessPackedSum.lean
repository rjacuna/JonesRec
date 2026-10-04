import JonesRec.Ore.Sys.FrobeniusPacked

/-! Carry-free packed certificates for a final weighted sum. Shared frame
polynomials are inputs once; no intermediate accumulator coordinates occur. -/
namespace JonesRec.Ore.Native
open Polynomial JonesRec.Ore.PackedNat JonesRec.Ore.Sys

/-- The exact integer weighted sum is determined by one packed natural equality.
The correction is nonnegative because every lifted weight/frame is nonnegative.
It vanishes only after mapping to the field of characteristic `p`. -/
theorem weighted_sum_of_packed (p base : ℕ) (t : ℕ)
    (weights : Fin t → ℕ) (frames : Fin t → List ℕ)
    (output correction : List ℕ)
    (hb : 0 < base)
    (hleft : (∑ j, weights j * (frames j).sum) < base)
    (hright : output.sum + p * correction.sum < base)
    (hpack : (∑ j, weights j * Nat.ofDigits base (frames j)) =
      Nat.ofDigits base output + p * Nat.ofDigits base correction) :
    (∑ j, C (weights j : ZMod p) * polyL ((frames j).map (Nat.cast : ℕ → ZMod p))) =
      polyL (output.map (Nat.cast : ℕ → ZMod p)) := by
  let P : ℕ[X] := ∑ j, C (weights j) * JonesRec.Ore.PackedNat.poly (frames j)
  let Q : ℕ[X] := JonesRec.Ore.PackedNat.poly output +
    C p * JonesRec.Ore.PackedNat.poly correction
  have hPQ : P = Q := nat_poly_eq_of_packed_eval hb
    (by simpa [P, Polynomial.eval_finsetSum, packedNat_eval_one] using hleft)
    (by simpa [Q, packedNat_eval_one] using hright)
    (by simpa [P, Q, Polynomial.eval_finsetSum, eval_poly] using hpack)
  have hZ := congrArg (Polynomial.map (Nat.castRingHom ℤ)) hPQ
  have hF := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hZ
  simp only [P, Q, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_C, Int.coe_castRingHom, Nat.coe_castRingHom, Int.cast_natCast] at hF
  change (∑ j, C (weights j : ZMod p) *
      (liftedNatPoly (frames j)).map (Int.castRingHom (ZMod p))) =
    (liftedNatPoly output).map (Int.castRingHom (ZMod p)) +
      C (p : ZMod p) * (liftedNatPoly correction).map (Int.castRingHom (ZMod p)) at hF
  simpa only [liftedNatPoly_mod, ZMod.natCast_self, C_0, zero_mul, add_zero] using hF

end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.weighted_sum_of_packed
