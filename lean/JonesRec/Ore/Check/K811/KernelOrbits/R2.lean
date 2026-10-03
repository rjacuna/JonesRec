import JonesRec.Ore.Check.K811N.Orbits
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace JonesRec.Ore.Check.K811.KernelOrbits.R2
open JonesRec.Ore.Sys JonesRec.Ore.Native
abbrev can : List ℚ := (K811N.orbsR.getD 2 ⟨[],0,0,[],false⟩).can
abbrev certificate : ℕ × ℕ := K811N.certR.getD 2 (0,0)
theorem check : IrrQOK certificate.1 can certificate.2 := by
  unfold IrrQOK scaleIntL
  norm_num [can, certificate, K811N.orbsR, K811N.certR]
  decide +kernel
theorem irreducible : Irreducible (polyQ can) := by
  haveI : Fact certificate.1.Prime := ⟨by decide +kernel⟩
  exact irreducible_polyQ_of_irrQOK check
end JonesRec.Ore.Check.K811.KernelOrbits.R2
#print axioms JonesRec.Ore.Check.K811.KernelOrbits.R2.irreducible
