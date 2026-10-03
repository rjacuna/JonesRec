import JonesRec.Ore.Check.K811.RemainderR0.Source00
import JonesRec.Ore.Check.K811N.Orbits
import JonesRec.Ore.Sys.CertBridge
namespace JonesRec.Ore.Check.K811.RemainderR0.OrbitBinding
open Polynomial JonesRec.Ore.Sys JonesRec.Ore.Native
abbrev can : List ℚ := [1,1]
abbrev orbitIndex : Fin K811N.orbsR.length := ⟨0, by decide +kernel⟩
theorem orbit_can : canOf K811N.orbsR orbitIndex = polyQ can := by rfl
theorem orbit_a : aOf K811N.orbsR orbitIndex = -12 := by decide +kernel
theorem orbit_w : wOf K811N.orbsR orbitIndex = 11 := by decide +kernel
theorem orbit_multiplicity :
    (∑ t ∈ Finset.range (wOf K811N.orbsR orbitIndex),
      onOf K811N.orbsR orbitIndex t) = 5 := by decide +kernel

theorem cache_divisor_list : Source00.M = ppowL (ptPolyL 2 can (-12)) 5 := by decide +kernel

theorem cache_divisor_actual : polyL Source00.M =
    ptPoly (2 : ℚ) (canOf K811N.orbsR orbitIndex) (aOf K811N.orbsR orbitIndex) ^
      (∑ t ∈ Finset.range (wOf K811N.orbsR orbitIndex),
        onOf K811N.orbsR orbitIndex t) := by
  rw [orbit_can, orbit_a, orbit_multiplicity, cache_divisor_list, polyL_ppowL,
    polyL_ptPolyL (by norm_num), pointPoly_eq_ptPoly 2 (by decide +kernel)]
  norm_num

theorem cache_monic : MonicL Source00.M 5 := by decide +kernel
end JonesRec.Ore.Check.K811.RemainderR0.OrbitBinding
#print axioms JonesRec.Ore.Check.K811.RemainderR0.OrbitBinding.cache_divisor_actual
#print axioms JonesRec.Ore.Check.K811.RemainderR0.OrbitBinding.cache_monic
