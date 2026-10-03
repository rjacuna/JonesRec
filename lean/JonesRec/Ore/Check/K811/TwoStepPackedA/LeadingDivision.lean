import JonesRec.Ore.Check.K811.TwoStepPackedA.ShiftBindings.Shift13
import JonesRec.Ore.Check.K811.TwoStepPackedA.OrbitBinding

/-! The packed shifted-leading quotient is a division of the actual
companion coefficient by the actual shifted canonical orbit polynomial. -/
namespace JonesRec.Ore.Check.K811.TwoStepPackedA.LeadingDivision
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv JonesRec.Ore.Sys

noncomputable abbrev divisor := ptPoly (2 : ℚ) (JonesRec.Ore.Sys.polyQ OrbitBinding.can) (-8)
noncomputable abbrev rb (i : ℕ) := (polyOfList (K811.A2 i)).map (Int.castRingHom ℚ)

theorem actual_leading_division : divisor ∣ shiftPoly (2 : ℚ) (rb 13) := by
  have h := congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ))
    shifted_leading.relation
  simp only [Polynomial.map_sub, Polynomial.map_mul] at h
  have hone : (signedNatPoly shifted_leading.ap shifted_leading.am).map
      (Int.castRingHom ℚ) = 1 := by
    simp [shifted_leading.ap, shifted_leading.am, signedNatPoly, liftedNatPoly,
      JonesRec.Ore.PackedNat.poly]
  have hzero : (signedNatPoly shifted_leading.cp shifted_leading.cm).map
      (Int.castRingHom ℚ) = 0 := by
    simp [shifted_leading.cp, shifted_leading.cm, signedNatPoly, liftedNatPoly,
      JonesRec.Ore.PackedNat.poly]
  rw [hone, hzero, ShiftBindings.Shift13.mapped_binding,
    OrbitBinding.point_binding] at h
  simp only [one_mul, zero_mul, sub_zero] at h
  refine ⟨(signedNatPoly shifted_leading.ep shifted_leading.em).map
    (Int.castRingHom ℚ) * C OrbitBinding.scale, ?_⟩
  calc
    shiftPoly (2 : ℚ) (rb 13) =
        (signedNatPoly shifted_leading.ep shifted_leading.em).map
          (Int.castRingHom ℚ) * (C OrbitBinding.scale * divisor) := h
    _ = divisor * ((signedNatPoly shifted_leading.ep shifted_leading.em).map
        (Int.castRingHom ℚ) * C OrbitBinding.scale) := by ring

end JonesRec.Ore.Check.K811.TwoStepPackedA.LeadingDivision
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedA.LeadingDivision.actual_leading_division
