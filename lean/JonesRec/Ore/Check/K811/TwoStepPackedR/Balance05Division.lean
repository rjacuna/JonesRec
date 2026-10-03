import JonesRec.Ore.Check.K811.TwoStepPackedR.SourceBindings.Source05
import JonesRec.Ore.Check.K811.TwoStepPackedR.SourceBindings.Source12
import JonesRec.Ore.Check.K811.TwoStepPackedR.ShiftBindings.Shift04
import JonesRec.Ore.Check.K811.TwoStepPackedR.ShiftBindings.Shift11
import JonesRec.Ore.Check.K811.TwoStepPackedR.LeadingDivision

namespace JonesRec.Ore.Check.K811.TwoStepPackedR.Balance05Division
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open LeadingDivision

theorem actual_balance5_division : divisor ∣
    rb 5 * shiftPoly (2 : ℚ) (rb 11) - rb 12 * shiftPoly (2 : ℚ) (rb 4) := by
  have h := congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ)) balance_5.relation
  simp only [Polynomial.map_sub, Polynomial.map_mul] at h
  have ha : (signedNatPoly balance_5.ap balance_5.am).map
      (Int.castRingHom ℚ) = rb 5 :=
    congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ))
      SourceBindings.Source05.source_binding
  have hb : (signedNatPoly balance_5.bp balance_5.bm).map
      (Int.castRingHom ℚ) = shiftPoly (2 : ℚ) (rb 11) :=
    ShiftBindings.Shift11.mapped_binding
  have hc : (signedNatPoly balance_5.cp balance_5.cm).map
      (Int.castRingHom ℚ) = rb 12 :=
    congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ))
      SourceBindings.Source12.source_binding
  have hf : (signedNatPoly balance_5.fp balance_5.fm).map
      (Int.castRingHom ℚ) = C OrbitBinding.scale * divisor :=
    OrbitBinding.point_binding
  rw [ha, hb, hc, ShiftBindings.Shift04.mapped_binding, hf] at h
  refine ⟨(signedNatPoly balance_5.ep balance_5.em).map
    (Int.castRingHom ℚ) * C OrbitBinding.scale, ?_⟩
  calc
    rb 5 * shiftPoly (2 : ℚ) (rb 11) - rb 12 * shiftPoly (2 : ℚ) (rb 4) =
        (signedNatPoly balance_5.ep balance_5.em).map
          (Int.castRingHom ℚ) * (C OrbitBinding.scale * divisor) := h
    _ = divisor * ((signedNatPoly balance_5.ep balance_5.em).map
        (Int.castRingHom ℚ) * C OrbitBinding.scale) := by ring

end JonesRec.Ore.Check.K811.TwoStepPackedR.Balance05Division
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedR.Balance05Division.actual_balance5_division
