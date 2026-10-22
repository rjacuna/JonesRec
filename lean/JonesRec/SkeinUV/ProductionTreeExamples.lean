import JonesRec.SkeinUV.ProductionTree
import Mathlib.Tactic.NormNum

/-! Small source-layout fixtures; all arithmetic is kernel checked. -/
namespace JonesRec.SkeinUV.ProductionTree.Examples
open JonesRec.TLC

/-- A block starts immediately after the first strand; one suffix strand. -/
def firstBlock : FusedState := ⟨2, [], 2, [(2,0)], 2, [(2,2)]⟩
/-- Both a prefix and a suffix surround a two-strand marked block. -/
def interiorBlock : FusedState := ⟨2, [(2,2)], 2, [(2,0)], 2, [(2,2)]⟩
/-- A three-strand block ends at the last strand. -/
def lastBlock : FusedState := ⟨2, [(2,2)], 2, [(2,0),(2,2)], 2, []⟩
/-- A singleton marked block has no internal block channel. -/
def singletonBlock : FusedState := ⟨2, [], 2, [], 2, [(2,2)]⟩

theorem decode_first : decode [2,2,2,2] [0,2,2] 1 2 = some firstBlock := by decide
theorem decode_interior : decode [2,2,2,2,2] [2,0,2,2] 2 2 = some interiorBlock := by decide
theorem decode_last : decode [2,2,2,2,2] [2,0,2,2] 2 3 = some lastBlock := by decide
theorem decode_singleton : decode [2,2,2] [2,2] 1 1 = some singletonBlock := by decide

example : decode [2,2,2,2] [0,2] 1 2 = none := by decide
example : decode [2,2,2,2] [0,2,2,2] 1 2 = none := by decide
example : decode [2,2,2,2] [0,2,2] 0 2 = none := by decide
example : decode [2,2,2,2] [0,2,2] 1 0 = none := by decide
example : decode [2,2,2,2] [0,2,2] 3 2 = none := by decide
example : decode [] [] 1 1 = none := by decide

/-- Internal block channels precede the terminal, as in the production tuple. -/
example : firstBlock.tree = .join 2 (.join 2 (.leaf 2) (.join 0 (.leaf 2) (.leaf 2))) (.leaf 2) := rfl

example : firstBlock.tree.Admissible := by
  norm_num [firstBlock, FusedState.tree, FusedState.left, FusedState.middle,
    chain, BinaryFusionTree.Admissible, BinaryFusionTree.colour]
example : (⟨2, [], 2, [(2,7)], 2, []⟩ : FusedState).tree.Admissible = False := by
  norm_num [FusedState.tree, FusedState.left, FusedState.middle,
    chain, BinaryFusionTree.Admissible, BinaryFusionTree.colour]

/-- Symbolically distinct vertex factors expose ordering and missing factors. -/
example {K : Type*} [Field K] (theta : ℕ → ℕ → ℕ → K) (delta : ℕ → K) :
    interiorBlock.normProduct theta delta =
      (theta 2 2 2/delta 2) * (theta 2 2 0/delta 0) *
      (theta 2 0 2/delta 2) * (theta 2 2 2/delta 2) := by
  simp [interiorBlock, FusedState.normProduct, FusedState.left, FusedState.middle,
    chain, chainProduct, BinaryFusionTree.colour]

end JonesRec.SkeinUV.ProductionTree.Examples
#print axioms JonesRec.SkeinUV.ProductionTree.Examples.decode_first
#print axioms JonesRec.SkeinUV.ProductionTree.Examples.decode_interior
#print axioms JonesRec.SkeinUV.ProductionTree.Examples.decode_last
#print axioms JonesRec.SkeinUV.ProductionTree.Examples.decode_singleton
