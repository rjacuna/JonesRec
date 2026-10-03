import JonesRec.Ore.Sys.FrobeniusFinal
import JonesRec.Ore.Check.K811.KernelOrbits.R3TailSplit.Step066
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.KernelOrbitSparseR
open JonesRec.Ore.Native JonesRec.Ore.Sys
theorem final_residue : PEq r66 [0,1] := by decide +kernel
#print axioms final_residue
theorem full_frobenius : polyL M ∣ Polynomial.X ^ (17 ^ 66) - Polynomial.X := by
  exact dvd_of_phiM_final_residue (p := 17) (f := M) (a := r66) (j := 66) power66 final_residue

end JonesRec.Ore.Check.K811.KernelOrbitSparseR

#print axioms JonesRec.Ore.Check.K811.KernelOrbitSparseR.full_frobenius
