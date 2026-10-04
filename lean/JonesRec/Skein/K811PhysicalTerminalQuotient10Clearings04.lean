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
theorem clearing16 (v N Z : K) : (Pd16 v N (N^2) Z)*(multiplier16 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd16,Pd16part0,Pd16part1,multiplier16,multiplier16part0,multiplier16part1,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9,commonDpart10,commonDpart11] <;> ring
theorem clearing17 (v N Z : K) : (Pd17 v N (N^2) Z)*(multiplier17 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd17,Pd17part0,Pd17part1,Pd17part2,multiplier17,multiplier17part0,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9,commonDpart10,commonDpart11] <;> ring
theorem clearing18 (v N Z : K) : (Pd18 v N (N^2) Z)*(multiplier18 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd18,Pd18part0,Pd18part1,Pd18part2,Pd18part3,Pd18part4,Pd18part5,multiplier18,multiplier18part0,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9,commonDpart10,commonDpart11] <;> ring
theorem clearing19 (v N Z : K) : (Pd19 v N (N^2) Z)*(multiplier19 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd19,Pd19part0,Pd19part1,multiplier19,multiplier19part0,multiplier19part1,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9,commonDpart10,commonDpart11] <;> ring

end
end JonesRec.Skein.K811PhysicalTerminalQuotient10
