import JonesRec.SkeinUV.SerialLift

/-! Whole serial contexts assembled from parsed tuple prefixes and suffixes. -/
namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC FusionSequence
noncomputable section
universe u
variable {K : Type*} [Field K]

namespace CrossingLayout

def context (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (s : CrossingLayout) :
    T.Hom s.terminal (s.prefixTree.colour+s.a+s.b) →ₗ[K]
      T.Hom (FusionSequence.Spine.finish s.terminal s.suffixEdges)
        (FusionSequence.Spine.widthAfter (s.prefixTree.width+s.a+s.b) (s.suffixEdges.map Prod.fst)) :=
  ((Spine.ofEdges s.terminal (s.prefixTree.width+s.a+s.b) s.suffixEdges).context T).comp
    (T.compL (T.wrn s.b (T.wrn s.a (s.prefixTree.eval T hδ))))

def afterFamily (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (s : CrossingLayout) (j : ℕ) :=
  s.context T hδ (T.swappedLeft s.prefixTree.colour s.a s.b s.terminal j)

/-- The actual full-width crossing acts through the generated context. -/
theorem crossing_naturality (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (s : CrossingLayout)
    (B : K) (i : ℕ) :
    T.comp (T.Xab B (FusionSequence.Spine.widthAfter (s.prefixTree.width+s.a+s.b)
      (s.suffixEdges.map Prod.fst)) s.prefixTree.width s.a s.b) (s.nativeFamily T hδ i) =
    s.context T hδ (T.comp (T.Xab B (s.prefixTree.colour+s.a+s.b) s.prefixTree.colour s.a s.b)
      (T.treeLeft s.prefixTree.colour s.a s.b s.terminal i)) := by
  have h := Spine.context_naturality T (T.Xab B (s.prefixTree.width+s.a+s.b) s.prefixTree.width s.a s.b)
    (T.comp (T.wrn s.b (T.wrn s.a (s.prefixTree.eval T hδ)))
      (T.treeLeft s.prefixTree.colour s.a s.b s.terminal i)) s.suffixEdges
  rw [Spine.lift_crossing T B s.prefixTree.width s.a s.b (by omega)] at h
  unfold nativeFamily
  change _ = ((Spine.ofEdges s.terminal (s.prefixTree.width+s.a+s.b) s.suffixEdges).context T)
    (T.comp (T.wrn s.b (T.wrn s.a (s.prefixTree.eval T hδ)))
      (T.comp (T.Xab B (s.prefixTree.colour+s.a+s.b) s.prefixTree.colour s.a s.b)
        (T.treeLeft s.prefixTree.colour s.a s.b s.terminal i)))
  rw [h,T.prefix_crossing _ (s.prefixTree.eval_gen T hδ)]

/-- No external context-preservation hypothesis: both outer pieces are the
ones computed from the source tuple. -/
theorem crossing_rows_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (s : CrossingLayout) (i : ℕ) (sign : Bool)
    (hi : TLCat.Adm s.prefixTree.colour s.a i ∧ TLCat.Adm i s.b s.terminal) :
    T.comp (T.Xab (if sign then A else A⁻¹)
      (FusionSequence.Spine.widthAfter (s.prefixTree.width+s.a+s.b) (s.suffixEdges.map Prod.fst))
      s.prefixTree.width s.a s.b) (s.nativeFamily T hδ i) =
    ∑ j ∈ Finset.range (s.prefixTree.colour+s.b+1),
      exchange A s.prefixTree.colour s.a s.b s.terminal sign i j • s.afterFamily T hδ j := by
  rw [s.crossing_naturality T hδ,
    T.crossing_treeLeft D hδ A hA h4 hδA hΔ s.prefixTree.colour s.a s.b s.terminal i sign hi,map_sum]
  simp only [map_smul,afterFamily]

end CrossingLayout
end
end JonesRec.SkeinUV.Serial
#print axioms JonesRec.SkeinUV.Serial.CrossingLayout.crossing_rows_sound

namespace JonesRec.SkeinUV.Serial.CrossingLayout
open JonesRec.TLC FusionSequence
noncomputable section
universe u
variable {K : Type*} [Field K]

def swapped (s : CrossingLayout) : CrossingLayout := {s with a := s.b, b := s.a}

theorem afterFamily_cast (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (s : CrossingLayout) (j : ℕ) :
    s.afterFamily T hδ j =
      T.comp (T.eqH (congrArg (fun n => FusionSequence.Spine.widthAfter n (s.suffixEdges.map Prod.fst))
        (by omega : s.prefixTree.width+s.b+s.a=s.prefixTree.width+s.a+s.b)))
        (s.swapped.nativeFamily T hδ j) := by
  change (Spine.ofEdges s.terminal (s.prefixTree.width+s.a+s.b) s.suffixEdges).context T
    (T.comp (T.wrn s.b (T.wrn s.a (s.prefixTree.eval T hδ)))
      (T.comp (T.eqH (by omega)) (T.treeLeft s.prefixTree.colour s.b s.a s.terminal j))) = _
  rw [← T.comp_assoc,T.wrnn_swap,T.comp_assoc,Spine.context_cast]
  rfl

theorem afterFamily_tree (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0)
    (s : CrossingLayout) (j : ℕ) : HEq ((s.swapped.tree j).eval T hδ) (s.afterFamily T hδ j) := by
  have h := s.swapped.nativeFamily_tree T hδ hΔ j
  rw [s.afterFamily_cast T hδ j]
  exact h.trans (Spine.postcast_heq T _ _).symm

end
end JonesRec.SkeinUV.Serial.CrossingLayout
