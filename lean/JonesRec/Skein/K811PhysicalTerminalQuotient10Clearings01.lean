import JonesRec.Skein.K811PhysicalTerminalQuotient10Data
namespace JonesRec.Skein.K811PhysicalTerminalQuotient10
open K811PhysicalColorUpperSharedFractions
open K811PhysicalOriginalFFlatData
open Holonomic.TerminalOriginalTensor811.Data
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
theorem clearing4 (v N Z : K) : (Pd4 v N (N^2) Z)*(multiplier4 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd4,Pd4part0,Pd4part1,Pd4part2,multiplier4,multiplier4part0,multiplier4part1,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9,commonDpart10,commonDpart11] <;> ring
theorem clearing5 (v N Z : K) : (Pd5 v N (N^2) Z)*(multiplier5 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd5,Pd5part0,Pd5part1,Pd5part2,multiplier5,multiplier5part0,multiplier5part1,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9,commonDpart10,commonDpart11] <;> ring
theorem clearing6 (v N Z : K) : (Pd6 v N (N^2) Z)*(multiplier6 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd6,Pd6part0,Pd6part1,multiplier6,multiplier6part0,multiplier6part1,multiplier6part2,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9,commonDpart10,commonDpart11] <;> ring
theorem clearing7 (v N Z : K) : (Pd7 v N (N^2) Z)*(multiplier7 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd7,Pd7part0,Pd7part1,multiplier7,multiplier7part0,multiplier7part1,multiplier7part2,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9,commonDpart10,commonDpart11] <;> ring

end
end JonesRec.Skein.K811PhysicalTerminalQuotient10
