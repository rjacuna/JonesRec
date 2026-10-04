import JonesRec.Ore.Check.K811.CoverageOrder2.Data
import JonesRec.Ore.Check.K811.KernelOrbits.RBankChecked
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order2
open JonesRec.Ore.Native
 theorem actual_orbits_binding : c.orbits = JonesRec.Ore.Check.K811N.orbsR := by decide +kernel
 theorem actual_irreducible_orbits : ∀ O ∈ c.orbits, Irreducible (polyQ O.can) := by
   rw [actual_orbits_binding]
   exact JonesRec.Ore.Check.K811.KernelOrbits.RBankChecked.irreducible_orbits
end JonesRec.Ore.Sys.K811Q2Order2
#print axioms JonesRec.Ore.Sys.K811Q2Order2.actual_orbits_binding
#print axioms JonesRec.Ore.Sys.K811Q2Order2.actual_irreducible_orbits
