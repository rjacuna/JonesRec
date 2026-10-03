import JonesRec.Ore.Sys.FrobeniusFinal
import JonesRec.Ore.Check.K811.KernelOrbits.R3RabinDispatch.PrimeCases
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.KernelOrbitSparseR
open JonesRec.Ore.Native JonesRec.Ore.Sys
theorem irreducible_mod : Irreducible (polyL M) :=
  irreducible_of_prime_frobenius M 66 actual_monic (by decide +kernel)
    actual_degree full_frobenius
    (coprime_prime_divisors_66 M prime_cases coprime2 coprime3 coprime11)
end JonesRec.Ore.Check.K811.KernelOrbitSparseR
#print axioms JonesRec.Ore.Check.K811.KernelOrbitSparseR.irreducible_mod
