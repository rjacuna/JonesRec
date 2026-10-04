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
theorem clearing12 (v N Z : K) : (Pd12 v N (N^2) Z)*(multiplier12 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd12,Pd12part0,Pd12part1,multiplier12,multiplier12part0,multiplier12part1,multiplier12part2,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9] <;> ring
theorem clearing13 (v N Z : K) : (Pd13 v N (N^2) Z)*(multiplier13 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd13,Pd13part0,multiplier13,multiplier13part0,multiplier13part1,multiplier13part2,multiplier13part3,multiplier13part4,multiplier13part5,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9] <;> ring
theorem clearing14 (v N Z : K) : (Pd14 v N (N^2) Z)*(multiplier14 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd14,Pd14part0,Pd14part1,Pd14part2,multiplier14,multiplier14part0,multiplier14part1,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9] <;> ring
theorem clearing15 (v N Z : K) : (Pd15 v N (N^2) Z)*(multiplier15 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd15,Pd15part0,Pd15part1,Pd15part2,multiplier15,multiplier15part0,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9] <;> ring

end
end JonesRec.Skein.K811PhysicalTerminalQuotient07
