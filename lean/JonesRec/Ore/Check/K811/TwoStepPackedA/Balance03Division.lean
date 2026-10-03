import JonesRec.Ore.Check.K811.TwoStepPackedA.SourceBindings.Source03
import JonesRec.Ore.Check.K811.TwoStepPackedA.SourceBindings.Source13
import JonesRec.Ore.Check.K811.TwoStepPackedA.ShiftBindings.Shift02
import JonesRec.Ore.Check.K811.TwoStepPackedA.ShiftBindings.Shift12
import JonesRec.Ore.Check.K811.TwoStepPackedA.LeadingDivision

namespace JonesRec.Ore.Check.K811.TwoStepPackedA.Balance03Division
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open LeadingDivision

theorem actual_balance3_division : divisor ∣
    rb 3 * shiftPoly (2 : ℚ) (rb 12) - rb 13 * shiftPoly (2 : ℚ) (rb 2) := by
  have h := congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ)) balance_3.relation
  simp only [Polynomial.map_sub, Polynomial.map_mul] at h
  have ha : (signedNatPoly balance_3.ap balance_3.am).map
      (Int.castRingHom ℚ) = rb 3 :=
    congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ))
      SourceBindings.Source03.source_binding
  have hb : (signedNatPoly balance_3.bp balance_3.bm).map
      (Int.castRingHom ℚ) = shiftPoly (2 : ℚ) (rb 12) :=
    ShiftBindings.Shift12.mapped_binding
  have hc : (signedNatPoly balance_3.cp balance_3.cm).map
      (Int.castRingHom ℚ) = rb 13 :=
    congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ))
      SourceBindings.Source13.source_binding
  have hf : (signedNatPoly balance_3.fp balance_3.fm).map
      (Int.castRingHom ℚ) = C OrbitBinding.scale * divisor :=
    OrbitBinding.point_binding
  rw [ha, hb, hc, ShiftBindings.Shift02.mapped_binding, hf] at h
  refine ⟨(signedNatPoly balance_3.ep balance_3.em).map
    (Int.castRingHom ℚ) * C OrbitBinding.scale, ?_⟩
  calc
    rb 3 * shiftPoly (2 : ℚ) (rb 12) - rb 13 * shiftPoly (2 : ℚ) (rb 2) =
        (signedNatPoly balance_3.ep balance_3.em).map
          (Int.castRingHom ℚ) * (C OrbitBinding.scale * divisor) := h
    _ = divisor * ((signedNatPoly balance_3.ep balance_3.em).map
        (Int.castRingHom ℚ) * C OrbitBinding.scale) := by ring

end JonesRec.Ore.Check.K811.TwoStepPackedA.Balance03Division
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedA.Balance03Division.actual_balance3_division
