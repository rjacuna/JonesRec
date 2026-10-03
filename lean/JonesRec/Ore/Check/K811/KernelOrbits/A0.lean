import JonesRec.Ore.Check.K811N.Orbits
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace JonesRec.Ore.Check.K811.KernelOrbits.A0
open JonesRec.Ore.Sys JonesRec.Ore.Native
abbrev can : List ℚ := (K811N.orbsA.getD 0 ⟨[],0,0,[],false⟩).can
abbrev certificate : ℕ × ℕ := K811N.certA.getD 0 (0,0)
theorem irreducible : Irreducible (polyQ can) := by
  have hlen : can.length = 2 := rfl
  have hmonic : can.getD (can.length - 1) 0 = 1 := by decide +kernel
  exact (prime_polyQ_of_lin (e := { gamma := 0, factor := can, mult := 1 }) hlen hmonic).irreducible

end JonesRec.Ore.Check.K811.KernelOrbits.A0
#print axioms JonesRec.Ore.Check.K811.KernelOrbits.A0.irreducible
