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
theorem clearing8 (v N Z : K) : (Pd8 v N (N^2) Z)*(multiplier8 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd8,Pd8part0,multiplier8,multiplier8part0,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
theorem clearing9 (v N Z : K) : (Pd9 v N (N^2) Z)*(multiplier9 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd9,Pd9part0,multiplier9,multiplier9part0,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring

end
end JonesRec.Skein.K811PhysicalTerminalQuotient08
