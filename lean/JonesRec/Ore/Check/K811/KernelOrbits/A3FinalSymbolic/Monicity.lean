import JonesRec.Ore.Check.K811.KernelOrbits.A3FinalSymbolic.Bezout41
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.KernelOrbitSparseA
open JonesRec.Ore.Native JonesRec.Ore.Sys
theorem actual_monic : (polyL M).Monic := (monic_polyL monic).1
#print axioms actual_monic
theorem actual_degree : (polyL M).natDegree = 82 := (monic_polyL monic).2
#print axioms actual_degree

end JonesRec.Ore.Check.K811.KernelOrbitSparseA
