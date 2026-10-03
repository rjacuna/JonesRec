import JonesRec.Ore.Check.K811.KernelOrbits.A3FinalSymbolic.Bezout2
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.KernelOrbitSparseA
open JonesRec.Ore.Native JonesRec.Ore.Sys
def bu41 : List (ZMod 131) := [81, 84, 106, 20, 35, 125, 91, 85, 98, 12, 7, 46, 67, 114, 66, 111, 114, 27, 2, 73, 61, 47, 68, 65, 68, 112, 121, 28, 21, 129, 106, 17, 1, 70, 96, 33, 42, 49, 71, 7, 109, 111, 78, 116, 66, 119, 42, 40, 14, 49, 126, 40, 107, 9, 118, 36, 98, 116, 27, 77, 24, 14, 52, 31, 16, 67, 125, 52, 54, 38, 27, 93, 130, 39, 31, 77, 73, 30, 80, 72, 83]
def bv41 : List (ZMod 131) := [102, 64, 35, 6, 103, 50, 82, 21, 106, 42, 37, 69, 110, 101, 70, 12, 119, 42, 88, 53, 88, 6, 130, 61, 99, 79, 31, 27, 70, 59, 12, 7, 124, 82, 126, 74, 43, 42, 21, 63, 39, 62, 50, 117, 41, 1, 111, 19, 113, 72, 59, 111, 46, 125, 76, 41, 52, 102, 30, 65, 112, 127, 28, 98, 62, 128, 119, 17, 126, 121, 90, 57, 61, 83, 112, 72, 104, 6, 32, 79, 102, 83]
theorem bezout41 : PEq (paddL (pmulL bu41 M) (pmulL bv41 (paddL r2 [0,-1]))) [1] := by decide +kernel
theorem coprime41 : IsCoprime (polyL M) (Polynomial.X ^ (131 ^ 2) - Polynomial.X) := isCoprime_of_checkpoint_bezout power2 bezout41
#print axioms bezout41
#print axioms coprime41

end JonesRec.Ore.Check.K811.KernelOrbitSparseA
