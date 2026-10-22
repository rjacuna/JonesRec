import JonesRec.SkeinUV.SerialInsertion

/-! Binding constructed serial contexts to the original tuple interpretation. -/
namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC FusionSequence
noncomputable section
universe u
variable {K : Type*} [Field K]

theorem widthAfter_eq (N : ℕ) (cs : List ℕ) : FusionSequence.Spine.widthAfter N cs = N+cs.sum := by
  induction cs generalizing N with
  | nil => simp [FusionSequence.Spine.widthAfter]
  | cons c cs ih => simp [FusionSequence.Spine.widthAfter,ih,Nat.add_assoc]

theorem castHom_heq (T : TLCat.{u} K) {r R n N : ℕ} (hr : r=R) (hn : n=N) (f : T.Hom r n) :
    HEq (T.comp (T.eqH hn) (T.comp f (T.eqH hr.symm))) f := by
  subst R N
  simp only [T.eqH_self,T.id_comp,T.comp_id]
  rfl

theorem basis_heq (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (R : ℕ) (cs ns : List ℕ)
    (hr : (Morse.serialTree cs ns).colour=R) (hn : (Morse.serialTree cs ns).width=cs.sum) :
    HEq (Morse.basis T hδ R cs ns) ((Morse.serialTree cs ns).eval T hδ) := by
  rw [Morse.basis,dif_pos ⟨hr,hn⟩]
  exact castHom_heq T hr hn _

namespace CrossingLayout

def root (s : CrossingLayout) := FusionSequence.Spine.finish s.terminal s.suffixEdges

theorem tree_root (s : CrossingLayout) (i : ℕ) : (s.tree i).colour = s.root := by
  rw [tree,chain_color]
  rfl

theorem prefix_width (s : CrossingLayout) : s.prefixTree.width = s.first+(s.prefixEdges.map Prod.fst).sum := by
  rw [prefixTree,chain_width,widthAfter_eq]
  rfl

theorem width_eq (s : CrossingLayout) :
    FusionSequence.Spine.widthAfter (s.prefixTree.width+s.a+s.b) (s.suffixEdges.map Prod.fst) = s.colors.sum := by
  rw [widthAfter_eq,s.prefix_width]
  simp only [colors,List.sum_append,List.sum_cons,List.sum_nil]
  omega

theorem tree_width (s : CrossingLayout) (i : ℕ) : (s.tree i).width=s.colors.sum := by
  rw [tree,chain_width]
  exact s.width_eq

theorem basis_nativeFamily (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0)
    (s : CrossingLayout) (i : ℕ) :
    Morse.basis T hδ s.root s.colors (s.state i) = T.comp (T.eqH s.width_eq) (s.nativeFamily T hδ i) := by
  apply eq_of_heq
  have h1 := basis_heq T hδ s.root s.colors (s.state i)
    (by rw [s.serialTree_eq]; exact s.tree_root i)
    (by rw [s.serialTree_eq]; exact s.tree_width i)
  rw [s.serialTree_eq] at h1
  exact h1.trans ((s.nativeFamily_tree T hδ hΔ i).trans (Spine.postcast_heq T s.width_eq _).symm)

theorem swapped_root (s : CrossingLayout) : s.swapped.root=s.root := rfl

theorem swapped_width (s : CrossingLayout) :
    FusionSequence.Spine.widthAfter (s.prefixTree.width+s.a+s.b) (s.suffixEdges.map Prod.fst) = s.swapped.colors.sum := by
  rw [widthAfter_eq,s.prefix_width]
  simp only [swapped,colors,List.sum_append,List.sum_cons,List.sum_nil]
  omega

theorem basis_afterFamily (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0)
    (s : CrossingLayout) (j : ℕ) :
    Morse.basis T hδ s.root s.swapped.colors (s.state j) = T.comp (T.eqH s.swapped_width) (s.afterFamily T hδ j) := by
  apply eq_of_heq
  have h1 := basis_heq T hδ s.swapped.root s.swapped.colors (s.swapped.state j)
    (by rw [s.swapped.serialTree_eq]; exact s.swapped.tree_root j)
    (by rw [s.swapped.serialTree_eq]; exact s.swapped.tree_width j)
  rw [s.swapped.serialTree_eq] at h1
  exact h1.trans ((s.afterFamily_tree T hδ hΔ j).trans (Spine.postcast_heq T s.swapped_width _).symm)

end CrossingLayout
end
end JonesRec.SkeinUV.Serial
