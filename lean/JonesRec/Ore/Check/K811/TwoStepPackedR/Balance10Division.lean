import JonesRec.Ore.Check.K811.TwoStepPackedR.SourceBindings.Source10
import JonesRec.Ore.Check.K811.TwoStepPackedR.SourceBindings.Source12
import JonesRec.Ore.Check.K811.TwoStepPackedR.ShiftBindings.Shift09
import JonesRec.Ore.Check.K811.TwoStepPackedR.ShiftBindings.Shift11
import JonesRec.Ore.Check.K811.TwoStepPackedR.LeadingDivision

namespace JonesRec.Ore.Check.K811.TwoStepPackedR.Balance10Division
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open LeadingDivision

theorem actual_balance10_division : divisor ∣
    rb 10 * shiftPoly (2 : ℚ) (rb 11) - rb 12 * shiftPoly (2 : ℚ) (rb 9) := by
  have h := congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ)) balance_10.relation
  simp only [Polynomial.map_sub, Polynomial.map_mul] at h
  have ha : (signedNatPoly balance_10.ap balance_10.am).map
      (Int.castRingHom ℚ) = rb 10 :=
    congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ))
      SourceBindings.Source10.source_binding
  have hb : (signedNatPoly balance_10.bp balance_10.bm).map
      (Int.castRingHom ℚ) = shiftPoly (2 : ℚ) (rb 11) :=
    ShiftBindings.Shift11.mapped_binding
  have hc : (signedNatPoly balance_10.cp balance_10.cm).map
      (Int.castRingHom ℚ) = rb 12 :=
    congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ))
      SourceBindings.Source12.source_binding
  have hf : (signedNatPoly balance_10.fp balance_10.fm).map
      (Int.castRingHom ℚ) = C OrbitBinding.scale * divisor :=
    OrbitBinding.point_binding
  rw [ha, hb, hc, ShiftBindings.Shift09.mapped_binding, hf] at h
  refine ⟨(signedNatPoly balance_10.ep balance_10.em).map
    (Int.castRingHom ℚ) * C OrbitBinding.scale, ?_⟩
  calc
    rb 10 * shiftPoly (2 : ℚ) (rb 11) - rb 12 * shiftPoly (2 : ℚ) (rb 9) =
        (signedNatPoly balance_10.ep balance_10.em).map
          (Int.castRingHom ℚ) * (C OrbitBinding.scale * divisor) := h
    _ = divisor * ((signedNatPoly balance_10.ep balance_10.em).map
        (Int.castRingHom ℚ) * C OrbitBinding.scale) := by ring

end JonesRec.Ore.Check.K811.TwoStepPackedR.Balance10Division
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedR.Balance10Division.actual_balance10_division
