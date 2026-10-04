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
theorem clearing12 (v N Z : K) : (Pd12 v N (N^2) Z)*(multiplier12 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd12,Pd12part0,Pd12part1,Pd12part2,multiplier12,multiplier12part0,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9,commonDpart10,commonDpart11] <;> ring
theorem clearing13 (v N Z : K) : (Pd13 v N (N^2) Z)*(multiplier13 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd13,Pd13part0,Pd13part1,Pd13part2,Pd13part3,Pd13part4,multiplier13,multiplier13part0,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9,commonDpart10,commonDpart11] <;> ring
theorem clearing14 (v N Z : K) : (Pd14 v N (N^2) Z)*(multiplier14 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd14,Pd14part0,Pd14part1,multiplier14,multiplier14part0,multiplier14part1,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9,commonDpart10,commonDpart11] <;> ring
theorem clearing15 (v N Z : K) : (Pd15 v N (N^2) Z)*(multiplier15 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd15,Pd15part0,Pd15part1,Pd15part2,multiplier15,multiplier15part0,multiplier15part1,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9,commonDpart10,commonDpart11] <;> ring

end
end JonesRec.Skein.K811PhysicalTerminalQuotient11
