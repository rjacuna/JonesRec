import JonesRec.Ore.Check.K811.KernelOrbits.R3FinalSymbolic.Frobenius
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.KernelOrbitSparseR
open JonesRec.Ore.Native JonesRec.Ore.Sys
def bu2 : List (ZMod 17) := [7, 11, 12, 4, 3, 12, 15, 10, 7, 15, 15, 8, 16, 10, 10, 8, 2, 4, 11, 6, 16, 9, 9, 10, 3, 16, 9, 9, 4, 15, 0, 15, 12, 7, 2, 1, 14, 11, 14, 1, 4, 5, 8, 10, 15, 12, 3, 4, 3, 3, 16, 1, 11, 14, 1, 13, 7, 4, 6, 0, 3, 13, 4, 4, 8]
def bv2 : List (ZMod 17) := [9, 16, 11, 12, 4, 3, 12, 15, 10, 7, 15, 15, 8, 16, 10, 10, 8, 2, 4, 11, 6, 16, 9, 9, 10, 3, 16, 9, 9, 4, 15, 0, 15, 12, 7, 2, 1, 14, 11, 14, 1, 4, 5, 8, 10, 15, 12, 3, 4, 3, 3, 16, 1, 11, 14, 1, 13, 7, 4, 6, 0, 3, 13, 4, 4, 8]
theorem bezout2 : PEq (paddL (pmulL bu2 M) (pmulL bv2 (paddL r33 [0,-1]))) [1] := by decide +kernel
theorem coprime2 : IsCoprime (polyL M) (Polynomial.X ^ (17 ^ 33) - Polynomial.X) := isCoprime_of_checkpoint_bezout power33 bezout2

end JonesRec.Ore.Check.K811.KernelOrbitSparseR

#print axioms JonesRec.Ore.Check.K811.KernelOrbitSparseR.coprime2
