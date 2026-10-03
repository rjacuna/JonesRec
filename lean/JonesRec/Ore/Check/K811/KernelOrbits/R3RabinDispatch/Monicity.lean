import JonesRec.Ore.Check.K811.KernelOrbits.R3FinalSymbolic.Bezout11
import JonesRec.Ore.Sys.FrobeniusFinal
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.KernelOrbitSparseR
open JonesRec.Ore.Native JonesRec.Ore.Sys
theorem actual_monic : (polyL M).Monic := (monic_polyL monic).1
#print axioms actual_monic
theorem actual_degree : (polyL M).natDegree = 66 := (monic_polyL monic).2

end JonesRec.Ore.Check.K811.KernelOrbitSparseR
#print axioms JonesRec.Ore.Check.K811.KernelOrbitSparseR.actual_degree
