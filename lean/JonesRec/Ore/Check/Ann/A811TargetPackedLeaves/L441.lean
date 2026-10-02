import JonesRec.Recon.PackedNatCandidate
import JonesRec.Ore.Check.Ann.A811TargetLeaves.L441

/-! Untrusted numeral candidates, independently bound to retained signed data.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
No target identity or Jones annihilation is asserted here. -/
namespace JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L441
open A811TargetLeaves.L441
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

noncomputable def packedPositive : ℕ := packed_nat_candidate% A811TargetLeaves.L441.packedPositive
noncomputable def packedNegative : ℕ := packed_nat_candidate% A811TargetLeaves.L441.packedNegative

theorem positive_computation : packedPositive = A811TargetLeaves.L441.packedPositive := by decide
theorem negative_computation : packedNegative = A811TargetLeaves.L441.packedNegative := by decide
theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^166) :=
  positive_computation.trans A811TargetLeaves.L441.packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^166) :=
  negative_computation.trans A811TargetLeaves.L441.packedNegative_binding

#print axioms positive_computation
#print axioms negative_computation
#print axioms packedPositive_binding
#print axioms packedNegative_binding
end JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L441
