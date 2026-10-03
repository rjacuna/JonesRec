import JonesRec.Ore.Check.K811.CoverageOrder1.Data
import JonesRec.Ore.Check.K811.KernelOrbits.ABankChecked
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order1
open JonesRec.Ore.Native
 theorem actual_orbits_binding : c.orbits = JonesRec.Ore.Check.K811N.orbsA := by decide +kernel
 theorem actual_irreducible_orbits : ∀ O ∈ c.orbits, Irreducible (polyQ O.can) := by
   rw [actual_orbits_binding]
   exact JonesRec.Ore.Check.K811.KernelOrbits.ABankChecked.irreducible_orbits
end JonesRec.Ore.Sys.K811Q2Order1
#print axioms JonesRec.Ore.Sys.K811Q2Order1.actual_orbits_binding
#print axioms JonesRec.Ore.Sys.K811Q2Order1.actual_irreducible_orbits
