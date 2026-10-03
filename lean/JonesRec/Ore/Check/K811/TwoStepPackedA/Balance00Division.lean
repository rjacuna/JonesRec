import JonesRec.Ore.Check.K811.TwoStepPackedA.SourceBindings.Source00
import JonesRec.Ore.Check.K811.TwoStepPackedA.ShiftBindings.Shift12
import JonesRec.Ore.Check.K811.TwoStepPackedA.LeadingDivision

namespace JonesRec.Ore.Check.K811.TwoStepPackedA.Balance00Division
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open LeadingDivision

theorem actual_balance0_division :
    divisor ∣ rb 0 * shiftPoly (2 : ℚ) (rb 12) := by
  have h := congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ)) balance_0.relation
  simp only [Polynomial.map_sub, Polynomial.map_mul] at h
  have ha : (signedNatPoly balance_0.ap balance_0.am).map
      (Int.castRingHom ℚ) = rb 0 :=
    congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ))
      SourceBindings.Source00.source_binding
  have hzero : (signedNatPoly balance_0.cp balance_0.cm).map
      (Int.castRingHom ℚ) = 0 := by
    simp [balance_0.cp, balance_0.cm, signedNatPoly, liftedNatPoly,
      JonesRec.Ore.PackedNat.poly]
  have hf : (signedNatPoly balance_0.fp balance_0.fm).map
      (Int.castRingHom ℚ) = C OrbitBinding.scale * divisor :=
    OrbitBinding.point_binding
  rw [ha, ShiftBindings.Shift12.mapped_binding, hzero, hf] at h
  simp only [zero_mul, sub_zero] at h
  refine ⟨(signedNatPoly balance_0.ep balance_0.em).map
    (Int.castRingHom ℚ) * C OrbitBinding.scale, ?_⟩
  calc
    rb 0 * shiftPoly (2 : ℚ) (rb 12) =
        (signedNatPoly balance_0.ep balance_0.em).map
          (Int.castRingHom ℚ) * (C OrbitBinding.scale * divisor) := h
    _ = divisor * ((signedNatPoly balance_0.ep balance_0.em).map
        (Int.castRingHom ℚ) * C OrbitBinding.scale) := by ring

end JonesRec.Ore.Check.K811.TwoStepPackedA.Balance00Division
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedA.Balance00Division.actual_balance0_division
