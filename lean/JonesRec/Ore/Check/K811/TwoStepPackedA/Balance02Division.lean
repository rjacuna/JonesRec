import JonesRec.Ore.Check.K811.TwoStepPackedA.SourceBindings.Source02
import JonesRec.Ore.Check.K811.TwoStepPackedA.SourceBindings.Source13
import JonesRec.Ore.Check.K811.TwoStepPackedA.ShiftBindings.Shift01
import JonesRec.Ore.Check.K811.TwoStepPackedA.ShiftBindings.Shift12
import JonesRec.Ore.Check.K811.TwoStepPackedA.LeadingDivision

namespace JonesRec.Ore.Check.K811.TwoStepPackedA.Balance02Division
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open LeadingDivision

theorem actual_balance2_division : divisor ∣
    rb 2 * shiftPoly (2 : ℚ) (rb 12) - rb 13 * shiftPoly (2 : ℚ) (rb 1) := by
  have h := congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ)) balance_2.relation
  simp only [Polynomial.map_sub, Polynomial.map_mul] at h
  have ha : (signedNatPoly balance_2.ap balance_2.am).map
      (Int.castRingHom ℚ) = rb 2 :=
    congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ))
      SourceBindings.Source02.source_binding
  have hb : (signedNatPoly balance_2.bp balance_2.bm).map
      (Int.castRingHom ℚ) = shiftPoly (2 : ℚ) (rb 12) :=
    ShiftBindings.Shift12.mapped_binding
  have hc : (signedNatPoly balance_2.cp balance_2.cm).map
      (Int.castRingHom ℚ) = rb 13 :=
    congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ))
      SourceBindings.Source13.source_binding
  have hf : (signedNatPoly balance_2.fp balance_2.fm).map
      (Int.castRingHom ℚ) = C OrbitBinding.scale * divisor :=
    OrbitBinding.point_binding
  rw [ha, hb, hc, ShiftBindings.Shift01.mapped_binding, hf] at h
  refine ⟨(signedNatPoly balance_2.ep balance_2.em).map
    (Int.castRingHom ℚ) * C OrbitBinding.scale, ?_⟩
  calc
    rb 2 * shiftPoly (2 : ℚ) (rb 12) - rb 13 * shiftPoly (2 : ℚ) (rb 1) =
        (signedNatPoly balance_2.ep balance_2.em).map
          (Int.castRingHom ℚ) * (C OrbitBinding.scale * divisor) := h
    _ = divisor * ((signedNatPoly balance_2.ep balance_2.em).map
        (Int.castRingHom ℚ) * C OrbitBinding.scale) := by ring

end JonesRec.Ore.Check.K811.TwoStepPackedA.Balance02Division
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedA.Balance02Division.actual_balance2_division
