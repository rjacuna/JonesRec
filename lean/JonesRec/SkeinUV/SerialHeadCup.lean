import JonesRec.SkeinUV.SerialRejectedCap

namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC FusionSequence
noncomputable section
universe u
variable {K : Type*} [Field K]

theorem first_cup_local (T : TLCat.{u} K) (c : ℕ) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) :
    T.comp (T.eqH (by omega : c+2=1+1+c)) (T.comp (T.cup c 0) (T.f c c)) =
      T.treeLeft 1 1 c c 0 := by
  have h := T.first_cup c (fun k _ => hΔ k)
  rw [T.wrn_cup' 0 0 c le_rfl] at h
  rw [T.comp_assoc,← T.comp_assoc (T.cup _ _) (T.eqH _),T.cup_eqH] at h
  simp only [← T.comp_assoc,T.eqH_comp_eqH] at h
  simpa only [T.comp_assoc] using h.symm

structure HeadInsertion where
  color : ℕ
  tailEdges : List (ℕ × ℕ)

namespace HeadInsertion

def source (s : HeadInsertion) : InsertionLayout := ⟨s.color,[],s.tailEdges⟩
def target (s : HeadInsertion) : CrossingLayout := ⟨1,[],1,s.color,s.color,s.tailEdges⟩
def root (s : HeadInsertion) := s.source.root
def cupAction (s : HeadInsertion) : Morse.Action := .cup [] s.source.sourceColors
def capAction (s : HeadInsertion) : Morse.Action := .cap [] s.source.sourceColors

theorem target_native (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (s : HeadInsertion) :
    s.target.nativeFamily T hδ 0 =
      (Spine.ofEdges s.color (1+1+s.color) s.tailEdges).context T (T.treeLeft 1 1 s.color s.color 0) := by
  change (Spine.ofEdges s.color (1+1+s.color) s.tailEdges).context T
    (T.comp (T.wrn s.color (T.wrn 1 (T.f 1 1))) (T.treeLeft 1 1 s.color s.color 0)) = _
  change (Spine.ofEdges s.color (1+1+s.color) s.tailEdges).context T
    (T.comp (T.wrn s.color (T.wrn 1 (T.id 1))) (T.treeLeft 1 1 s.color s.color 0)) = _
  rw [T.wrn_id,T.wrn_id,T.id_comp]

theorem cup_native (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (s : HeadInsertion) :
    T.comp (T.eqH (congrArg (fun n => FusionSequence.Spine.widthAfter n (s.tailEdges.map Prod.fst))
      (by omega : s.color+2=1+1+s.color)))
      (T.comp (Spine.liftMap T (T.cup s.color 0) s.tailEdges) (s.source.sourceNative T hδ)) =
      s.target.nativeFamily T hδ 0 := by
  rw [s.target_native]
  change T.comp (T.eqH _) (T.comp (Spine.liftMap T (T.cup s.color 0) s.tailEdges)
    ((Spine.ofEdges s.color s.color s.tailEdges).context T (T.f s.color s.color))) = _
  rw [Spine.context_naturality,← Spine.context_cast T (by omega : s.color+2=1+1+s.color),first_cup_local T s.color hΔ]

theorem cup_matrix (T : TLCat.{u} K) (A : K) (hδ : T.δ ≠ 0) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (s : HeadInsertion) :
    T.comp (s.cupAction.code.eval T A) (Morse.basis T hδ s.root s.cupAction.input s.source.sourceState) =
      Morse.basis T hδ s.root s.cupAction.output (s.target.state 0) := by
  have hs := s.source.basis_source T hδ hΔ
  have ht := s.target.basis_nativeFamily T hδ hΔ 0
  have hn := s.cup_native T hδ hΔ
  dsimp only [cupAction,Morse.Action.code,Morse.Code.eval,Morse.Action.input,Morse.Action.output,List.nil_append]
  rw [T.comp_assoc]
  change T.comp (T.eqH _) (T.comp (T.cup s.source.sourceColors.sum 0)
    (Morse.basis T hδ s.root s.source.sourceColors s.source.sourceState)) = _
  erw [hs,← T.comp_assoc (T.cup _ _) (T.eqH _),T.cup_eqH]
  have hc : s.cupAction.output=s.target.colors := by
    simp [cupAction,target,source,InsertionLayout.sourceColors,CrossingLayout.colors,Morse.Action.output]
  have hb : HEq (Morse.basis T hδ s.root s.cupAction.output (s.target.state 0))
      (Morse.basis T hδ s.target.root s.target.colors (s.target.state 0)) := by
    rw [hc]
    rfl
  apply eq_of_heq
  apply HEq.trans ?_ hb.symm
  rw [ht,← hn,Spine.lift_cup T _ _ (by omega)]
  dsimp only [source,InsertionLayout.prefixTree,ProductionTree.chain,List.foldl_nil,BinaryFusionTree.width]
  simp only [T.comp_assoc]
  exact ((Spine.postcast_heq T _ _).trans (Spine.postcast_heq T _ _)).trans
    ((Spine.postcast_heq T _ _).trans ((Spine.postcast_heq T _ _).trans (Spine.postcast_heq T _ _))).symm

end HeadInsertion
end
end JonesRec.SkeinUV.Serial
#print axioms JonesRec.SkeinUV.Serial.HeadInsertion.cup_matrix

namespace JonesRec.SkeinUV.Serial.HeadInsertion
open JonesRec.TLC
noncomputable section
universe u
variable {K : Type*} [Field K]

theorem cup_sound (T : TLCat.{u} K) (A : K) (hδ : T.δ ≠ 0) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (s : HeadInsertion) :
    Frontier.denote (Morse.basis T hδ s.root s.cupAction.output)
      (kernel A s.cupAction.input s.cupAction.event s.source.sourceState) =
      T.comp (s.cupAction.code.eval T A) (Morse.basis T hδ s.root s.cupAction.input s.source.sourceState) := by
  have hr : rows A s.cupAction.input s.source.sourceState s.cupAction.event=[(s.target.state 0,1)] := by
    simp [rows,cupAction,source,target,Morse.Action.input,Morse.Action.event,
      InsertionLayout.sourceColors,InsertionLayout.sourceState,CrossingLayout.state]
  rw [kernel,hr,FuseLocal.denote_collect]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,one_smul]
  exact (s.cup_matrix T A hδ hΔ).symm

theorem cap_cup (T : TLCat.{u} K) (A : K) (s : HeadInsertion) :
    T.comp (s.capAction.code.eval T A) (s.cupAction.code.eval T A)=T.δ • T.id s.cupAction.input.sum := by
  change T.comp (T.comp (T.cap s.source.sourceColors.sum 0) (T.eqH _))
    (T.comp (T.eqH _) (T.cup s.source.sourceColors.sum 0)) = _
  rw [T.comp_assoc,← T.comp_assoc (T.eqH _),T.eqH_comp_eqH,T.eqH_self,T.id_comp,T.loop _ _ (by omega)]
  rfl

theorem cap_sound (T : TLCat.{u} K) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (s : HeadInsertion) :
    Frontier.denote (Morse.basis T hδ s.root s.capAction.output)
      (kernel A s.capAction.input s.capAction.event (s.target.state 0)) =
      T.comp (s.capAction.code.eval T A) (Morse.basis T hδ s.root s.capAction.input (s.target.state 0)) := by
  have hr : rows A s.capAction.input (s.target.state 0) s.capAction.event=[(s.source.sourceState,Engine.loop A 1)] := by
    simp [rows,capAction,source,target,Morse.Action.input,Morse.Action.event,
      InsertionLayout.sourceColors,InsertionLayout.sourceState,CrossingLayout.state]
  rw [kernel,hr,FuseLocal.denote_collect]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [loop_one T A hA h4 hδA]
  have hb := s.cup_matrix T A hδ hΔ
  change T.δ • Morse.basis T hδ s.root s.cupAction.input s.source.sourceState =
    T.comp (s.capAction.code.eval T A) (Morse.basis T hδ s.root s.cupAction.output (s.target.state 0))
  erw [← hb,← T.comp_assoc,s.cap_cup T A,T.comp_smul_left,T.id_comp]
  rfl

end
end JonesRec.SkeinUV.Serial.HeadInsertion
#print axioms JonesRec.SkeinUV.Serial.HeadInsertion.cup_sound
#print axioms JonesRec.SkeinUV.Serial.HeadInsertion.cap_sound
