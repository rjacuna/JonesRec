import JonesRec.Ore.Check.K811.LeadingA0Source00Column00.SourceBinding
import JonesRec.Ore.Sys.LeadingResidueDivision
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace JonesRec.Ore.Check.K811.LeadingA0Source00Column00.QuotientBinding
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv

noncomputable def pi : ℚ[X] := X + C (1 / 8192)
noncomputable def actualSource : ℚ[X] := (polyOfList (K811.A2 0)).map (Int.castRingHom ℚ)
noncomputable def quotient : ℚ[X] := (signedNatPoly Quotient.fp Quotient.fm).map (Int.castRingHom ℚ)

theorem actual_quotient : actualSource = pi * quotient := by
  have h := congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ)) Quotient.relation
  simp only [Polynomial.map_sub, Polynomial.map_mul] at h
  have ha : (signedNatPoly Quotient.ap Quotient.am).map (Int.castRingHom ℚ) =
      C (8192 : ℚ) * actualSource := by
    rw [SourceBinding.actual_source_scaled, Polynomial.map_mul, Polynomial.map_C]
    rfl
  have hb : (signedNatPoly Quotient.bp Quotient.bm).map (Int.castRingHom ℚ) = 1 := by
    simp [Quotient.bp, Quotient.bm, signedNatPoly, liftedNatPoly, JonesRec.Ore.PackedNat.poly]
  have hc : (signedNatPoly Quotient.cp Quotient.cm).map (Int.castRingHom ℚ) = 0 := by
    simp [Quotient.cp, Quotient.cm, signedNatPoly, liftedNatPoly, JonesRec.Ore.PackedNat.poly]
  have he : (signedNatPoly Quotient.ep Quotient.em).map (Int.castRingHom ℚ) =
      C (8192 : ℚ) * pi := by
    simp [Quotient.ep, Quotient.em, signedNatPoly, liftedNatPoly,
      JonesRec.Ore.PackedNat.poly, pi, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_X]
    have hunit : C (8192 : ℚ) * C ((8192 : ℚ)⁻¹) = 1 := by
      rw [← C_mul]
      norm_num
    have hnat : C (8192 : ℚ) = (8192 : ℚ[X]) :=
      map_natCast (C : ℚ →+* ℚ[X]) 8192
    rw [mul_add, hunit, hnat]
    ring
  rw [ha, hb, hc, he] at h
  simp only [mul_one, zero_mul, sub_zero] at h
  apply mul_left_cancel₀ (show C (8192 : ℚ) ≠ 0 by exact C_ne_zero.mpr (by norm_num))
  simpa only [quotient, mul_assoc] using h

theorem actual_source_holds : LeadingResidue.Holds pi 1 actualSource quotient := by
  refine ⟨quotient, ?_, ?_⟩
  · simpa only [pow_one] using actual_quotient
  · simp

end JonesRec.Ore.Check.K811.LeadingA0Source00Column00.QuotientBinding
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source00Column00.QuotientBinding.actual_quotient
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source00Column00.QuotientBinding.actual_source_holds
