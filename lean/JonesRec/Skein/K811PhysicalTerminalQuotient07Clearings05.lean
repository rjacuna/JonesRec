import JonesRec.Skein.K811PhysicalTerminalQuotient07Data
namespace JonesRec.Skein.K811PhysicalTerminalQuotient07
open K811PhysicalColorUpperSharedFractions
open K811PhysicalOriginalFFlatData
open Holonomic.TerminalOriginalTensor811.Data
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
theorem clearing20 (v N Z : K) : (Pd20 v N (N^2) Z)*(multiplier20 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd20,Pd20part0,Pd20part1,Pd20part2,multiplier20,multiplier20part0,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9] <;> ring
theorem clearing21 (v N Z : K) : (Pd21 v N (N^2) Z)*(multiplier21 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd21,Pd21part0,Pd21part1,Pd21part2,multiplier21,multiplier21part0,multiplier21part1,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9] <;> ring

end
end JonesRec.Skein.K811PhysicalTerminalQuotient07
