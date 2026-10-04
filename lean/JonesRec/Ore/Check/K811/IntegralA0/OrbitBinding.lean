import JonesRec.Ore.Check.K811.IntegralA0.Modulus
import JonesRec.Ore.Check.K811N.Orbits
import JonesRec.Ore.Sys.CertBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.IntegralA0.OrbitBinding
open JonesRec.Ore.Native JonesRec.Ore.Sys
open Polynomial
abbrev can : List ℚ := [(1 : ℚ), (1 : ℚ)]
abbrev orbitIndex : Fin K811N.orbsA.length := ⟨0, by decide +kernel⟩
theorem orbit_can : canOf K811N.orbsA orbitIndex = polyQ can := by rfl
theorem orbit_a : aOf K811N.orbsA orbitIndex = -13 := by decide +kernel
theorem orbit_w : wOf K811N.orbsA orbitIndex = 12 := by decide +kernel
theorem orbit_power : (∑ t ∈ Finset.range (wOf K811N.orbsA orbitIndex), onOf K811N.orbsA orbitIndex t) = 6 := by decide +kernel
theorem forward_modulus_list : shiftL (8192 : ℚ) JonesRec.Ore.Check.K811.IntegralA0.Modulus.M = (ppowL (ptPolyL 2 can (-13)) 6).map ((302231454903657293676544 : ℚ) * ·) := by decide +kernel
theorem forward_actual_modulus : JonesRec.Ore.DCurv.shiftPoly (8192 : ℚ) (polyL JonesRec.Ore.Check.K811.IntegralA0.Modulus.M) = C (302231454903657293676544 : ℚ) * ptPoly (2 : ℚ) (canOf K811N.orbsA orbitIndex) (aOf K811N.orbsA orbitIndex) ^ (∑ t ∈ Finset.range (wOf K811N.orbsA orbitIndex), onOf K811N.orbsA orbitIndex t) := by
  rw [orbit_can, orbit_a, orbit_power]
  change (polyL JonesRec.Ore.Check.K811.IntegralA0.Modulus.M).comp (C (8192 : ℚ) * X) = _
  rw [← polyL_shiftL, forward_modulus_list, polyL_map_mul, polyL_ppowL, polyL_ptPolyL (by norm_num), pointPoly_eq_ptPoly 2 (by decide +kernel)]
  norm_num

end JonesRec.Ore.Check.K811.IntegralA0.OrbitBinding
#print axioms JonesRec.Ore.Check.K811.IntegralA0.OrbitBinding.orbit_can
#print axioms JonesRec.Ore.Check.K811.IntegralA0.OrbitBinding.orbit_a
#print axioms JonesRec.Ore.Check.K811.IntegralA0.OrbitBinding.orbit_w
#print axioms JonesRec.Ore.Check.K811.IntegralA0.OrbitBinding.orbit_power
#print axioms JonesRec.Ore.Check.K811.IntegralA0.OrbitBinding.forward_modulus_list
#print axioms JonesRec.Ore.Check.K811.IntegralA0.OrbitBinding.forward_actual_modulus
