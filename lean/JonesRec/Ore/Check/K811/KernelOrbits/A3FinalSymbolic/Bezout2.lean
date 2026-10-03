import JonesRec.Ore.Check.K811.KernelOrbits.A3FinalSymbolic.Frobenius
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.KernelOrbitSparseA
open JonesRec.Ore.Native JonesRec.Ore.Sys
def bu2 : List (ZMod 131) := [12, 78, 53, 30, 6, 106, 69, 70, 72, 107, 18, 126, 65, 88, 55, 50, 51, 119, 9, 50, 17, 53, 67, 60, 5, 52, 69, 27, 112, 87, 130, 78, 68, 22, 1, 39, 60, 31, 38, 33, 103, 8, 120, 83, 44, 39, 20, 39, 122, 122, 19, 103, 127, 7, 35, 17, 5, 51, 79, 125, 97, 99, 129, 74, 100, 95, 65, 30, 19, 27, 127, 4, 14, 90, 58, 111, 68, 52, 118, 19, 101]
def bv2 : List (ZMod 131) := [12, 42, 78, 53, 30, 6, 106, 69, 70, 72, 107, 18, 126, 65, 88, 55, 50, 51, 119, 9, 50, 17, 53, 67, 60, 5, 52, 69, 27, 112, 87, 130, 78, 68, 22, 1, 39, 60, 31, 38, 33, 103, 8, 120, 83, 44, 39, 20, 39, 122, 122, 19, 103, 127, 7, 35, 17, 5, 51, 79, 125, 97, 99, 129, 74, 100, 95, 65, 30, 19, 27, 127, 4, 14, 90, 58, 111, 68, 52, 118, 19, 101]
theorem bezout2 : PEq (paddL (pmulL bu2 M) (pmulL bv2 (paddL r41 [0,-1]))) [1] := by decide +kernel
theorem coprime2 : IsCoprime (polyL M) (Polynomial.X ^ (131 ^ 41) - Polynomial.X) := isCoprime_of_checkpoint_bezout power41 bezout2
#print axioms bezout2
#print axioms coprime2

end JonesRec.Ore.Check.K811.KernelOrbitSparseA
