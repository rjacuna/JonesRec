import JonesRec.Ore.Sys.FrobeniusFinal
import JonesRec.Ore.Check.K811.KernelOrbits.A3FinalSymbolic.Step082
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.KernelOrbitSparseA
open JonesRec.Ore.Native JonesRec.Ore.Sys
theorem final_residue : PEq r82 [0,1] := by decide +kernel
#print axioms final_residue
theorem full_frobenius : polyL M ∣ Polynomial.X ^ (131 ^ 82) - Polynomial.X :=
  dvd_of_phiM_final_residue (p := 131) (f := M) (a := r82) (j := 82) power82 final_residue
#print axioms full_frobenius

end JonesRec.Ore.Check.K811.KernelOrbitSparseA
