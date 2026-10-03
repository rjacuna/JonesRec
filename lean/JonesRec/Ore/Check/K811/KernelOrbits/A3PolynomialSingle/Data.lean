import JonesRec.Ore.Sys.FrobeniusPolynomialStep
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 100000
namespace JonesRec.Ore.Check.K811.KernelOrbitSparseA
open JonesRec.Ore.Native JonesRec.Ore.Sys
def fn : List ℕ := [58, 47, 62, 54, 69, 125, 110, 58, 119, 12, 1, 13, 120, 100, 12, 23, 24, 40, 78, 8, 48, 16, 81, 109, 24, 35, 6, 67, 46, 104, 60, 76, 16, 125, 93, 116, 115, 57, 15, 32, 66, 24, 96, 124, 25, 31, 115, 2, 82, 121, 11, 76, 123, 10, 33, 87, 6, 39, 93, 7, 113, 16, 46, 31, 130, 93, 24, 93, 112, 123, 17, 13, 61, 112, 111, 89, 110, 27, 120, 90, 59, 47, 1]
def M : List (ZMod 131) := fn.map (Nat.cast : ℕ → ZMod 131)
instance : Fact (Nat.Prime 131) := ⟨by decide +kernel⟩
theorem monic : MonicL M 82 := by decide +kernel
def rn0 : List ℕ := [0,1]
def r0 : List (ZMod 131) := rn0.map (Nat.cast : ℕ → ZMod 131)
theorem power0 : phiM M r0 = phiM M [0,1] ^ (131 ^ 0) := by simp [r0,rn0]

end JonesRec.Ore.Check.K811.KernelOrbitSparseA
#print axioms JonesRec.Ore.Check.K811.KernelOrbitSparseA.power0
