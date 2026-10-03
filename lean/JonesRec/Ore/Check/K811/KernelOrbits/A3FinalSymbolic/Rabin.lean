import JonesRec.Ore.Sys.FrobeniusFinalTwo
import JonesRec.Ore.Check.K811.KernelOrbits.A3FinalSymbolic.PrimeCases
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.KernelOrbitSparseA
open JonesRec.Ore.Native JonesRec.Ore.Sys
theorem irreducible_mod : Irreducible (polyL M) :=
  irreducible_of_prime_frobenius M 82 actual_monic (by decide +kernel) actual_degree full_frobenius
    (coprime_prime_divisors_82 M prime_cases coprime2 coprime41)
#print axioms irreducible_mod

end JonesRec.Ore.Check.K811.KernelOrbitSparseA
