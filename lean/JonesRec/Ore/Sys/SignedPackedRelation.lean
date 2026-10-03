import JonesRec.Ore.Sys.FrobeniusPacked

/-! A carry-free check of a*b-c*d=e*f over integer polynomials. This is the
arithmetic shape of a two-step orbit column balance divided by its primitive
orbit polynomial. Source and orbit bindings remain explicit client proofs. -/
namespace JonesRec.Ore.Native
open Polynomial JonesRec.Ore.PackedNat

noncomputable def signedNatPoly (plus minus : List ℕ) : ℤ[X] :=
  liftedNatPoly plus - liftedNatPoly minus

theorem relation_of_packed (base : ℕ)
    (ap am bp bm cp cm dp dm ep em fp fm : List ℕ)
    (hb : 0 < base)
    (hleft : ap.sum*bp.sum + am.sum*bm.sum + cp.sum*dm.sum + cm.sum*dp.sum +
      ep.sum*fm.sum + em.sum*fp.sum < base)
    (hright : ap.sum*bm.sum + am.sum*bp.sum + cp.sum*dp.sum + cm.sum*dm.sum +
      ep.sum*fp.sum + em.sum*fm.sum < base)
    (hpack : Nat.ofDigits base ap * Nat.ofDigits base bp +
      Nat.ofDigits base am * Nat.ofDigits base bm +
      Nat.ofDigits base cp * Nat.ofDigits base dm +
      Nat.ofDigits base cm * Nat.ofDigits base dp +
      Nat.ofDigits base ep * Nat.ofDigits base fm +
      Nat.ofDigits base em * Nat.ofDigits base fp =
      Nat.ofDigits base ap * Nat.ofDigits base bm +
      Nat.ofDigits base am * Nat.ofDigits base bp +
      Nat.ofDigits base cp * Nat.ofDigits base dp +
      Nat.ofDigits base cm * Nat.ofDigits base dm +
      Nat.ofDigits base ep * Nat.ofDigits base fp +
      Nat.ofDigits base em * Nat.ofDigits base fm) :
    signedNatPoly ap am * signedNatPoly bp bm -
      signedNatPoly cp cm * signedNatPoly dp dm =
      signedNatPoly ep em * signedNatPoly fp fm := by
  let P := poly ap * poly bp + poly am * poly bm +
    poly cp * poly dm + poly cm * poly dp + poly ep * poly fm + poly em * poly fp
  let Q := poly ap * poly bm + poly am * poly bp +
    poly cp * poly dp + poly cm * poly dm + poly ep * poly fp + poly em * poly fm
  have hPQ : P = Q := nat_poly_eq_of_packed_eval hb
    (by simpa [P, packedNat_eval_one] using hleft)
    (by simpa [Q, packedNat_eval_one] using hright)
    (by simpa [P, Q, eval_poly] using hpack)
  have hZ := congrArg (Polynomial.map (Nat.castRingHom ℤ)) hPQ
  change Polynomial.map (Nat.castRingHom ℤ) P =
    Polynomial.map (Nat.castRingHom ℤ) Q at hZ
  simp only [P, Q, Polynomial.map_add, Polynomial.map_mul] at hZ
  change liftedNatPoly ap * liftedNatPoly bp + liftedNatPoly am * liftedNatPoly bm +
    liftedNatPoly cp * liftedNatPoly dm + liftedNatPoly cm * liftedNatPoly dp +
    liftedNatPoly ep * liftedNatPoly fm + liftedNatPoly em * liftedNatPoly fp =
    liftedNatPoly ap * liftedNatPoly bm + liftedNatPoly am * liftedNatPoly bp +
    liftedNatPoly cp * liftedNatPoly dp + liftedNatPoly cm * liftedNatPoly dm +
    liftedNatPoly ep * liftedNatPoly fp + liftedNatPoly em * liftedNatPoly fm at hZ
  unfold signedNatPoly
  linear_combination hZ

end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.relation_of_packed
