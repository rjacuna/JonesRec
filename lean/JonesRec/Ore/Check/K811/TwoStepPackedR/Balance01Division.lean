import JonesRec.Ore.Check.K811.TwoStepPackedR.SourceBindings.Source01
import JonesRec.Ore.Check.K811.TwoStepPackedR.SourceBindings.Source12
import JonesRec.Ore.Check.K811.TwoStepPackedR.ShiftBindings.Shift00
import JonesRec.Ore.Check.K811.TwoStepPackedR.ShiftBindings.Shift11
import JonesRec.Ore.Check.K811.TwoStepPackedR.LeadingDivision

namespace JonesRec.Ore.Check.K811.TwoStepPackedR.Balance01Division
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open LeadingDivision

theorem actual_balance1_division : divisor ∣
    rb 1 * shiftPoly (2 : ℚ) (rb 11) - rb 12 * shiftPoly (2 : ℚ) (rb 0) := by
  have h := congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ)) balance_1.relation
  simp only [Polynomial.map_sub, Polynomial.map_mul] at h
  have ha : (signedNatPoly balance_1.ap balance_1.am).map
      (Int.castRingHom ℚ) = rb 1 :=
    congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ))
      SourceBindings.Source01.source_binding
  have hb : (signedNatPoly balance_1.bp balance_1.bm).map
      (Int.castRingHom ℚ) = shiftPoly (2 : ℚ) (rb 11) :=
    ShiftBindings.Shift11.mapped_binding
  have hc : (signedNatPoly balance_1.cp balance_1.cm).map
      (Int.castRingHom ℚ) = rb 12 :=
    congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ))
      SourceBindings.Source12.source_binding
  have hf : (signedNatPoly balance_1.fp balance_1.fm).map
      (Int.castRingHom ℚ) = C OrbitBinding.scale * divisor :=
    OrbitBinding.point_binding
  rw [ha, hb, hc, ShiftBindings.Shift00.mapped_binding, hf] at h
  refine ⟨(signedNatPoly balance_1.ep balance_1.em).map
    (Int.castRingHom ℚ) * C OrbitBinding.scale, ?_⟩
  calc
    rb 1 * shiftPoly (2 : ℚ) (rb 11) - rb 12 * shiftPoly (2 : ℚ) (rb 0) =
        (signedNatPoly balance_1.ep balance_1.em).map
          (Int.castRingHom ℚ) * (C OrbitBinding.scale * divisor) := h
    _ = divisor * ((signedNatPoly balance_1.ep balance_1.em).map
        (Int.castRingHom ℚ) * C OrbitBinding.scale) := by ring

end JonesRec.Ore.Check.K811.TwoStepPackedR.Balance01Division
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedR.Balance01Division.actual_balance1_division
