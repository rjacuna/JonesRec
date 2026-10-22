import JonesRec.SkeinUV.SerialCrossingCompiler

/-! Cup and cap slices interpreted in the original whole-tuple basis. -/
namespace JonesRec.SkeinUV.Serial.InsertionLayout
open JonesRec.TLC FusionSequence
noncomputable section
universe u
variable {K : Type*} [Field K]

def localLayout (s : InsertionLayout) : CrossingLayout :=
  ⟨s.first,s.prefixEdges,1,1,s.prefixTree.colour,s.suffixEdges⟩

def root (s : InsertionLayout) := FusionSequence.Spine.finish s.prefixTree.colour s.suffixEdges

theorem prefix_width (s : InsertionLayout) : s.prefixTree.width=s.first+(s.prefixEdges.map Prod.fst).sum := by
  rw [prefixTree,chain_width,widthAfter_eq]
  rfl

theorem source_width (s : InsertionLayout) :
    FusionSequence.Spine.widthAfter s.prefixTree.width (s.suffixEdges.map Prod.fst)=s.sourceColors.sum := by
  rw [widthAfter_eq,s.prefix_width]
  simp [sourceColors,Nat.add_assoc]

theorem target_width (s : InsertionLayout) :
    FusionSequence.Spine.widthAfter (s.prefixTree.width+1+1) (s.suffixEdges.map Prod.fst)=s.targetColors.sum := by
  simpa only [localLayout,CrossingLayout.prefixTree,prefixTree,CrossingLayout.colors,targetColors,
    List.singleton_append,List.cons_append,List.nil_append,List.append_assoc] using s.localLayout.width_eq

theorem serial_source (s : InsertionLayout) :
    Morse.serialTree s.sourceColors s.sourceState = ProductionTree.chain s.prefixTree s.suffixEdges := by
  simp only [sourceColors,sourceState,Morse.serialTree,zip_projections_append,zip_projections]
  exact chain_append _ _ _

theorem basis_source (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0)
    (s : InsertionLayout) :
    Morse.basis T hδ s.root s.sourceColors s.sourceState =
      T.comp (T.eqH s.source_width) (s.sourceNative T hδ) := by
  apply eq_of_heq
  have h1 := basis_heq T hδ s.root s.sourceColors s.sourceState
    (by rw [s.serial_source,chain_color]; rfl)
    (by rw [s.serial_source,chain_width]; exact s.source_width)
  rw [s.serial_source] at h1
  exact h1.trans ((chain_eval T hδ hΔ _ _).trans (Spine.postcast_heq T s.source_width _).symm)

theorem basis_target (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0)
    (s : InsertionLayout) (i : ℕ) :
    Morse.basis T hδ s.root s.targetColors (s.targetState i) =
      T.comp (T.eqH s.target_width) (s.targetNative T hδ i) := by
  have hc : s.localLayout.colors=s.targetColors := by
    simp [localLayout,CrossingLayout.colors,targetColors,List.append_assoc]
  have ht : Morse.serialTree s.targetColors (s.targetState i)=s.localLayout.tree i := by
    rw [← hc]
    exact s.localLayout.serialTree_eq i
  apply eq_of_heq
  have h := basis_heq T hδ s.root s.targetColors (s.targetState i)
    (by rw [ht]; exact s.localLayout.tree_root i)
    (by rw [ht,CrossingLayout.tree,chain_width]; exact s.target_width)
  rw [ht] at h
  exact h.trans ((s.localLayout.nativeFamily_tree T hδ hΔ i).trans
    (Spine.postcast_heq T s.target_width _).symm)

theorem previous_runtime (s : InsertionLayout) :
    (if 1<s.position then s.sourceState.getD (s.position-2) 0 else s.sourceColors.headD 0)=s.prefixTree.colour := by
  simp only [position,sourceState,sourceColors,List.headD_cons]
  rw [prefixTree,chain_color]
  change (if 1<s.prefixEdges.length+1 then _ else s.first)=FusionSequence.Spine.finish s.first s.prefixEdges
  convert previous_index s.first s.prefixEdges (s.suffixEdges.map Prod.snd) using 1
  split <;> split <;> simp_all <;> omega

theorem rows_cup (A : K) (s : InsertionLayout) :
    rows A s.sourceColors s.sourceState (.cup s.position)=
      (FuseLocal.integerCandidates s.prefixTree.colour 1 s.prefixTree.colour 1).map fun i =>
        (s.targetState i,Engine.recouple A 1 1 0 s.prefixTree.colour s.prefixTree.colour i) := by
  have hp : s.position≠0 := by simp [position]
  simp only [rows,if_neg hp,s.previous_runtime,s.insertion]

theorem rows_cap (A : K) (s : InsertionLayout) (i : ℕ) :
    rows A s.targetColors (s.targetState i) (.cap s.position)=
      [(s.sourceState,Engine.recouple A s.prefixTree.colour 1 i 1 s.prefixTree.colour 0*Engine.loop A 1)] := by
  have hp : s.position≠0 := by simp [position]
  have ha : s.targetColors.getD s.position 0=1 := by simp [targetColors,position]
  have hx : (if 1<s.position then (s.targetState i).getD (s.position-2) 0 else s.targetColors.headD 0)=s.prefixTree.colour := by
    have h := previous_index s.first s.prefixEdges (i::s.prefixTree.colour::s.suffixEdges.map Prod.snd)
    by_cases hp0 : s.prefixEdges.length=0
    · have he : s.prefixEdges=[] := by simpa using hp0
      simp [targetState,targetColors,position,he,prefixTree,ProductionTree.chain,BinaryFusionTree.colour]
    · have hpos : 1<s.position := by unfold position; omega
      rw [if_pos hpos]
      rw [prefixTree,chain_color]
      simpa only [targetState,position,if_neg hp0,BinaryFusionTree.colour,
        show s.prefixEdges.length+1-2=s.prefixEdges.length-1 by omega] using h
  have hi : (s.targetState i).getD (s.position-1) 0=i := by simp [targetState,position]
  have hy : (s.targetState i).getD s.position 0=s.prefixTree.colour := by simp [targetState,position]
  simp only [rows,if_neg hp,ha,hx,hi,hy,ite_true,s.deletion]

end
end JonesRec.SkeinUV.Serial.InsertionLayout
#print axioms JonesRec.SkeinUV.Serial.InsertionLayout.rows_cap
