import JonesRec.Ore.Check.K811.Jones113Residual
import JonesRec.Ore.Check.K811.KernelWindowNonzero
import JonesRec.Ore.Check.K811.Jones113Color0Table
import JonesRec.Ore.Check.K811.Jones113Color1Table
import JonesRec.Ore.Check.K811.Jones113Color2Table
import JonesRec.Ore.Check.K811.Jones113Color3Table
import JonesRec.Ore.Check.K811.Jones113Color4Table
import JonesRec.Ore.Check.K811.Jones113Color5Table
import JonesRec.Ore.Check.K811.Jones113Color6Table
import JonesRec.Ore.Check.K811.Jones113Color7Table
import JonesRec.Ore.Check.K811.Jones113Color8Table
import JonesRec.Ore.Check.K811.Jones113Color9Table
import JonesRec.Ore.Check.K811.Jones113Color10Table
import JonesRec.Ore.Check.K811.Jones113Color11Split.Actual
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Actual

/-! Concrete actual-source nonzero residual. This does not prove annihilation.
The final germ statement explicitly assumes the input operator annihilates
pointwise, as permitted for the conditional minimality certificate. -/
namespace JonesRec.Ore.Check.K811.Jones113
open JonesRec.Ore JonesRec.Ore.ListPoly LaurentPolynomial
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem modular_residual_value :
    LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 113))
      (Units.mk0 (2 : ZMod 113) two_ne_zero) residual = 22 := by
  rw [modular_residual_eq_engine]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [Color0Table.engine_color0,
    Color1Table.engine_color1,
    Color2Table.engine_color2,
    Color3Table.engine_color3,
    Color4Table.engine_color4,
    Color5Table.engine_color5,
    Color6Table.engine_color6,
    Color7Table.engine_color7,
    Color8Table.engine_color8,
    Color9Table.engine_color9,
    Color10Table.engine_color10,
    Color11Table.engine_color11,
    Color12Table.engine_color12]
  decide +kernel

theorem actual_window_ne_zero : vseq (fAt 2 actualSequence) 0 ≠ 0 := by
  apply actual_window_ne_zero_of_modular_residual
  rw [modular_residual_value]
  decide +kernel

theorem actual_Rop_smul_ne_zero
    (hAf : PointwiseAnn actualSequence) :
    Rop • (fAt 2 actualSequence : Gm ℚ) ≠ 0 :=
  Rop_smul_ne_zero_of_window actualSequence hAf actual_window_ne_zero

#print axioms modular_residual_value
#print axioms actual_window_ne_zero
#print axioms actual_Rop_smul_ne_zero
end JonesRec.Ore.Check.K811.Jones113
