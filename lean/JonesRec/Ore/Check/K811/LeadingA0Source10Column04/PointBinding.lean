import JonesRec.Ore.Check.K811.LeadingA0Source10Column04.Data
import JonesRec.Ore.Sys.CertBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0Source10Column04.PointBinding
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv JonesRec.Ore.Sys
theorem point_binding : C (Data.dp⁻¹) * Data.P = Data.divisor := by
  have hp : polyL (ptPolyL 2 (JonesRec.Ore.Check.K811N.orbsA.get Data.orbitIndex).can (JonesRec.Ore.Check.K811N.orbsA.get Data.orbitIndex).a) = Data.divisor := by
    rw [polyL_ptPolyL (by norm_num), pointPoly_eq_ptPoly 2 (by decide +kernel)]
    norm_num [Data.divisor, canOf, aOf]
  have hl : ptPolyL 2 (JonesRec.Ore.Check.K811N.orbsA.get Data.orbitIndex).can (JonesRec.Ore.Check.K811N.orbsA.get Data.orbitIndex).a =
      Data.piInteger.map (fun z => Data.dp⁻¹ * (z : ℚ)) := by decide +kernel
  rw [hl] at hp
  have hm : Data.piInteger.map (fun z => Data.dp⁻¹ * (z : ℚ)) =
      (Data.piInteger.map (Int.cast : ℤ → ℚ)).map (Data.dp⁻¹ * ·) := by decide +kernel
  rw [hm, polyL_map_mul, polyL_map_intCast'] at hp
  exact hp
end JonesRec.Ore.Check.K811.LeadingA0Source10Column04.PointBinding
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source10Column04.PointBinding.point_binding
