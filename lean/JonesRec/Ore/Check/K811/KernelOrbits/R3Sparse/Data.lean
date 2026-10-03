import JonesRec.Ore.Sys.FrobeniusSparse
import JonesRec.Ore.Sys.FrobeniusPacked
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 100000
namespace JonesRec.Ore.Check.K811.KernelOrbitSparseR
open JonesRec.Ore.Native JonesRec.Ore.Sys
def fn : List ℕ := [8, 8, 14, 10, 15, 9, 5, 8, 9, 5, 11, 11, 2, 3, 5, 4, 2, 10, 4, 15, 5, 8, 5, 5, 1, 12, 3, 16, 11, 1, 0, 9, 14, 8, 6, 2, 0, 16, 5, 4, 7, 12, 15, 3, 11, 9, 10, 8, 15, 10, 13, 16, 11, 14, 4, 7, 3, 5, 16, 15, 11, 8, 13, 11, 10, 8, 1]
def M : List (ZMod 17) := fn.map (Nat.cast : ℕ → ZMod 17)
instance : Fact (Nat.Prime 17) := ⟨by decide +kernel⟩
theorem monic : MonicL M 66 := by decide +kernel
def rn0 : List ℕ := [0,1]
def r0 : List (ZMod 17) := rn0.map (Nat.cast : ℕ → ZMod 17)
theorem power0 : phiM M r0 = phiM M [0,1] ^ (17 ^ 0) := by simp [r0,rn0]

end JonesRec.Ore.Check.K811.KernelOrbitSparseR
#print axioms JonesRec.Ore.Check.K811.KernelOrbitSparseR.power0
