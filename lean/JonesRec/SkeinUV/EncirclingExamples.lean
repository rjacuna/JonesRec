import JonesRec.SkeinUV.EncirclingProduction

namespace JonesRec.SkeinUV.Encircling.Examples
open JonesRec.TLC ProductionTree

def fused : FusedState := ⟨1,[],1,[(1,2)],1,[(1,0)]⟩

example : fused.blockPath=[false,true] := rfl
example : fused.channels.getD (fused.position+fused.blockSize-3) 0=2 := by decide
example : (shapeOf fused.tree).selected (labelsOf fused.tree) fused.blockPath=some 2 := by
  simpa [fused,FusedState.middle,chain,BinaryFusionTree.colour] using fused.block_selected

example : ({fused with block := []}).runtimeChannel=1 := by
  rw [FusedState.runtimeChannel_eq_middle]
  rfl

theorem block_index : fused.channels.getD (fused.position+fused.blockSize-3) 0=fused.middle.colour :=
  fused.block_channel_index (by decide)

universe u
variable {K : Type*} [Field K] [DecidableEq K]

theorem loop_on_fused_block (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0)
    (hδA : T.HδB A) (hΔ : ∀ k, JW.Δ T.δ k≠0) (j : ℕ) :
    (shapeOf fused.tree).markedLoops (labelsOf fused.tree) fused.blockPath j T hδ A =
      (-Engine.casimir A 2)^j • (shapeOf fused.tree).eval (labelsOf fused.tree) T hδ := by
  exact FusionShape.markedLoops_eigen _ _ _ 2 j
    (by simpa [fused,FusedState.middle,chain,BinaryFusionTree.colour] using fused.block_selected)
    T D hδ A hA h4 hδA hΔ

example (A : K) : Engine.twist A 2 1 3 true = A^(2:ℤ) := twist_top A 2
example (A : K) : Engine.twist A 2 1 1 true = -A^(-4:ℤ) := by simpa using twist_bottom A 1

end JonesRec.SkeinUV.Encircling.Examples
#print axioms JonesRec.SkeinUV.Encircling.Examples.block_index
#print axioms JonesRec.SkeinUV.Encircling.Examples.loop_on_fused_block
