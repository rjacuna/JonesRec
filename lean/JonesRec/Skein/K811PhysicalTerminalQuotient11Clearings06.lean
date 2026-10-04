import JonesRec.Skein.K811PhysicalTerminalQuotient11Data
namespace JonesRec.Skein.K811PhysicalTerminalQuotient11
open K811PhysicalColorUpperSharedFractions
open K811PhysicalOriginalFFlatData
open Holonomic.TerminalOriginalTensor811.Data
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
theorem clearing24 (v N Z : K) : (Pd24 v N (N^2) Z)*(multiplier24 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd24,Pd24part0,multiplier24,multiplier24part0,multiplier24part1,multiplier24part2,multiplier24part3,multiplier24part4,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9,commonDpart10,commonDpart11] <;> ring

end
end JonesRec.Skein.K811PhysicalTerminalQuotient11
