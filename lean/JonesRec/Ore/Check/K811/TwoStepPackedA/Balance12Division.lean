import JonesRec.Ore.Check.K811.TwoStepPackedA.SourceBindings.Source12
import JonesRec.Ore.Check.K811.TwoStepPackedA.SourceBindings.Source13
import JonesRec.Ore.Check.K811.TwoStepPackedA.ShiftBindings.Shift11
import JonesRec.Ore.Check.K811.TwoStepPackedA.ShiftBindings.Shift12
import JonesRec.Ore.Check.K811.TwoStepPackedA.LeadingDivision

namespace JonesRec.Ore.Check.K811.TwoStepPackedA.Balance12Division
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open LeadingDivision

theorem actual_balance12_division : divisor ∣
    rb 12 * shiftPoly (2 : ℚ) (rb 12) - rb 13 * shiftPoly (2 : ℚ) (rb 11) := by
  have h := congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ)) balance_12.relation
  simp only [Polynomial.map_sub, Polynomial.map_mul] at h
  have ha : (signedNatPoly balance_12.ap balance_12.am).map
      (Int.castRingHom ℚ) = rb 12 :=
    congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ))
      SourceBindings.Source12.source_binding
  have hb : (signedNatPoly balance_12.bp balance_12.bm).map
      (Int.castRingHom ℚ) = shiftPoly (2 : ℚ) (rb 12) :=
    ShiftBindings.Shift12.mapped_binding
  have hc : (signedNatPoly balance_12.cp balance_12.cm).map
      (Int.castRingHom ℚ) = rb 13 :=
    congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ))
      SourceBindings.Source13.source_binding
  have hf : (signedNatPoly balance_12.fp balance_12.fm).map
      (Int.castRingHom ℚ) = C OrbitBinding.scale * divisor :=
    OrbitBinding.point_binding
  rw [ha, hb, hc, ShiftBindings.Shift11.mapped_binding, hf] at h
  refine ⟨(signedNatPoly balance_12.ep balance_12.em).map
    (Int.castRingHom ℚ) * C OrbitBinding.scale, ?_⟩
  calc
    rb 12 * shiftPoly (2 : ℚ) (rb 12) - rb 13 * shiftPoly (2 : ℚ) (rb 11) =
        (signedNatPoly balance_12.ep balance_12.em).map
          (Int.castRingHom ℚ) * (C OrbitBinding.scale * divisor) := h
    _ = divisor * ((signedNatPoly balance_12.ep balance_12.em).map
        (Int.castRingHom ℚ) * C OrbitBinding.scale) := by ring

end JonesRec.Ore.Check.K811.TwoStepPackedA.Balance12Division
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedA.Balance12Division.actual_balance12_division
