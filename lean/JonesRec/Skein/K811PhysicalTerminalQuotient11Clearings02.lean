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
theorem clearing8 (v N Z : K) : (Pd8 v N (N^2) Z)*(multiplier8 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd8,Pd8part0,Pd8part1,multiplier8,multiplier8part0,multiplier8part1,multiplier8part2,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9,commonDpart10,commonDpart11] <;> ring
theorem clearing9 (v N Z : K) : (Pd9 v N (N^2) Z)*(multiplier9 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd9,Pd9part0,Pd9part1,multiplier9,multiplier9part0,multiplier9part1,multiplier9part2,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9,commonDpart10,commonDpart11] <;> ring
theorem clearing10 (v N Z : K) : (Pd10 v N (N^2) Z)*(multiplier10 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd10,Pd10part0,multiplier10,multiplier10part0,multiplier10part1,multiplier10part2,multiplier10part3,multiplier10part4,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9,commonDpart10,commonDpart11] <;> ring
theorem clearing11 (v N Z : K) : (Pd11 v N (N^2) Z)*(multiplier11 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd11,Pd11part0,multiplier11,multiplier11part0,multiplier11part1,multiplier11part2,multiplier11part3,multiplier11part4,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9,commonDpart10,commonDpart11] <;> ring

end
end JonesRec.Skein.K811PhysicalTerminalQuotient11
