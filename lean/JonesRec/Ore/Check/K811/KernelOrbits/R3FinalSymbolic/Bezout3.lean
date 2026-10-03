import JonesRec.Ore.Check.K811.KernelOrbits.R3FinalSymbolic.Bezout2
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.KernelOrbitSparseR
open JonesRec.Ore.Native JonesRec.Ore.Sys
def bu3 : List (ZMod 17) := [3, 15, 10, 1, 0, 13, 6, 10, 2, 15, 6, 11, 15, 2, 8, 13, 2, 13, 4, 14, 2, 5, 10, 2, 7, 15, 1, 13, 1, 14, 2, 3, 8, 7, 4, 14, 15, 4, 0, 3, 12, 10, 13, 4, 11, 1, 9, 6, 4, 12, 2, 8, 5, 0, 15, 2, 10, 1, 8, 0, 6, 10, 6, 0, 8]
def bv3 : List (ZMod 17) := [8, 4, 1, 5, 0, 2, 5, 5, 10, 15, 2, 3, 15, 9, 0, 10, 1, 2, 11, 13, 12, 1, 11, 8, 14, 14, 5, 3, 15, 13, 15, 16, 11, 13, 1, 11, 5, 3, 14, 4, 14, 6, 1, 1, 0, 16, 2, 5, 2, 7, 4, 2, 3, 13, 10, 9, 10, 2, 5, 16, 15, 7, 6, 8, 3, 16]
theorem bezout3 : PEq (paddL (pmulL bu3 M) (pmulL bv3 (paddL r22 [0,-1]))) [1] := by decide +kernel
theorem coprime3 : IsCoprime (polyL M) (Polynomial.X ^ (17 ^ 22) - Polynomial.X) := isCoprime_of_checkpoint_bezout power22 bezout3

end JonesRec.Ore.Check.K811.KernelOrbitSparseR

#print axioms JonesRec.Ore.Check.K811.KernelOrbitSparseR.coprime3
