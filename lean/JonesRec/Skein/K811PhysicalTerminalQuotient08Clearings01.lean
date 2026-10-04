import JonesRec.Skein.K811PhysicalTerminalQuotient08Data
namespace JonesRec.Skein.K811PhysicalTerminalQuotient08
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
  simp only [Pd4,Pd4part0,multiplier4,multiplier4part0,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
theorem clearing5 (v N Z : K) : (Pd5 v N (N^2) Z)*(multiplier5 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd5,Pd5part0,multiplier5,multiplier5part0,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
theorem clearing6 (v N Z : K) : (Pd6 v N (N^2) Z)*(multiplier6 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd6,Pd6part0,multiplier6,multiplier6part0,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
theorem clearing7 (v N Z : K) : (Pd7 v N (N^2) Z)*(multiplier7 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd7,Pd7part0,multiplier7,multiplier7part0,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring

end
end JonesRec.Skein.K811PhysicalTerminalQuotient08
