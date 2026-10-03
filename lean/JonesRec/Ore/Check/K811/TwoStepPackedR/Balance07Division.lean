import JonesRec.Ore.Check.K811.TwoStepPackedR.SourceBindings.Source07
import JonesRec.Ore.Check.K811.TwoStepPackedR.SourceBindings.Source12
import JonesRec.Ore.Check.K811.TwoStepPackedR.ShiftBindings.Shift06
import JonesRec.Ore.Check.K811.TwoStepPackedR.ShiftBindings.Shift11
import JonesRec.Ore.Check.K811.TwoStepPackedR.LeadingDivision

namespace JonesRec.Ore.Check.K811.TwoStepPackedR.Balance07Division
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open LeadingDivision

theorem actual_balance7_division : divisor ∣
    rb 7 * shiftPoly (2 : ℚ) (rb 11) - rb 12 * shiftPoly (2 : ℚ) (rb 6) := by
  have h := congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ)) balance_7.relation
  simp only [Polynomial.map_sub, Polynomial.map_mul] at h
  have ha : (signedNatPoly balance_7.ap balance_7.am).map
      (Int.castRingHom ℚ) = rb 7 :=
    congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ))
      SourceBindings.Source07.source_binding
  have hb : (signedNatPoly balance_7.bp balance_7.bm).map
      (Int.castRingHom ℚ) = shiftPoly (2 : ℚ) (rb 11) :=
    ShiftBindings.Shift11.mapped_binding
  have hc : (signedNatPoly balance_7.cp balance_7.cm).map
      (Int.castRingHom ℚ) = rb 12 :=
    congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ))
      SourceBindings.Source12.source_binding
  have hf : (signedNatPoly balance_7.fp balance_7.fm).map
      (Int.castRingHom ℚ) = C OrbitBinding.scale * divisor :=
    OrbitBinding.point_binding
  rw [ha, hb, hc, ShiftBindings.Shift06.mapped_binding, hf] at h
  refine ⟨(signedNatPoly balance_7.ep balance_7.em).map
    (Int.castRingHom ℚ) * C OrbitBinding.scale, ?_⟩
  calc
    rb 7 * shiftPoly (2 : ℚ) (rb 11) - rb 12 * shiftPoly (2 : ℚ) (rb 6) =
        (signedNatPoly balance_7.ep balance_7.em).map
          (Int.castRingHom ℚ) * (C OrbitBinding.scale * divisor) := h
    _ = divisor * ((signedNatPoly balance_7.ep balance_7.em).map
        (Int.castRingHom ℚ) * C OrbitBinding.scale) := by ring

end JonesRec.Ore.Check.K811.TwoStepPackedR.Balance07Division
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedR.Balance07Division.actual_balance7_division
