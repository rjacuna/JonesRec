import JonesRec.Ore.Native.PolyMod

/-! Packed integer quotients bind a low-degree source cache to its actual
polynomial in a quotient algebra, with an explicitly nonzero clearing scalar. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace JonesRec.Ore.Native
open Polynomial JonesRec.Ore.Sys

theorem phiM_of_integer_quotient (M cs : List ℚ)
    (source quotient divisor remainder : ℤ[X]) (target : List ℚ)
    (alpha beta : ℚ) (halpha : alpha ≠ 0)
    (hrel : source = quotient * divisor + remainder)
    (hsource : source.map (Int.castRingHom ℚ) = C alpha * polyL target)
    (hdivisor : divisor.map (Int.castRingHom ℚ) = C beta * polyL M)
    (hremainder : remainder.map (Int.castRingHom ℚ) = C alpha * polyL cs) :
    phiM M cs = phiM M target := by
  let psi : ℚ[X] →+* ℚ[X] ⧸ Ideal.span ({polyL M} : Set ℚ[X]) := Ideal.Quotient.mk _
  have hz : psi (polyL M) = 0 := by
    apply (Ideal.Quotient.eq_zero_iff_mem).2
    exact Ideal.subset_span (by simp)
  have h := congrArg (fun p : ℤ[X] => psi (p.map (Int.castRingHom ℚ))) hrel
  simp only [Polynomial.map_add, Polynomial.map_mul, hsource, hdivisor, hremainder,
    map_add, map_mul, hz, mul_zero, zero_add] at h
  have hunit : IsUnit (psi (C alpha)) :=
    (isUnit_iff_ne_zero.mpr halpha).map (psi.comp Polynomial.C)
  exact (hunit.mul_left_cancel h).symm

end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.phiM_of_integer_quotient
