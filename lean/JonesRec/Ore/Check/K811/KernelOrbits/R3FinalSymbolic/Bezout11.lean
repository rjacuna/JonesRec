import JonesRec.Ore.Check.K811.KernelOrbits.R3FinalSymbolic.Bezout3
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.KernelOrbitSparseR
open JonesRec.Ore.Native JonesRec.Ore.Sys
def bu11 : List (ZMod 17) := [9, 14, 1, 15, 12, 11, 16, 9, 5, 6, 1, 5, 8, 9, 12, 8, 12, 7, 0, 9, 16, 6, 3, 4, 8, 7, 3, 9, 16, 11, 0, 11, 16, 14, 11, 5, 4, 7, 7, 0, 12, 9, 0, 11, 0, 15, 11, 11, 2, 6, 4, 14, 5, 1, 14, 9, 11, 7, 4, 12, 12, 1, 4, 11, 11]
def bv11 : List (ZMod 17) := [4, 6, 11, 10, 13, 10, 16, 5, 1, 11, 4, 10, 8, 16, 6, 13, 12, 16, 6, 2, 10, 11, 10, 14, 11, 3, 2, 7, 7, 6, 4, 14, 1, 4, 4, 15, 7, 8, 0, 5, 3, 8, 10, 14, 9, 13, 13, 7, 7, 11, 5, 5, 7, 15, 14, 15, 12, 5, 0, 0, 7, 15, 9, 16, 2, 16]
theorem bezout11 : PEq (paddL (pmulL bu11 M) (pmulL bv11 (paddL r6 [0,-1]))) [1] := by decide +kernel
theorem coprime11 : IsCoprime (polyL M) (Polynomial.X ^ (17 ^ 6) - Polynomial.X) := isCoprime_of_checkpoint_bezout power6 bezout11

end JonesRec.Ore.Check.K811.KernelOrbitSparseR

#print axioms JonesRec.Ore.Check.K811.KernelOrbitSparseR.coprime11
