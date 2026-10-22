import JonesRec.SkeinUV.SerialHead

/-! A cap with a nonreturning channel contributes no native or sparse row. -/
namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC FusionSequence
noncomputable section
universe u
variable {K : Type*} [Field K]

theorem previous_at (first : ℕ) (es : List (ℕ × ℕ)) (tail : List ℕ) :
    (if 1<es.length+1 then (es.map Prod.snd++tail).getD (es.length+1-2) 0 else first)=
      FusionSequence.Spine.finish first es := by
  have h := previous_index first es tail
  by_cases hz : es.length=0
  · have he : es=[] := by simpa using hz
    simp [he,FusionSequence.Spine.finish]
  · have hp : 1<es.length+1 := by omega
    simpa only [if_pos hp,if_neg hz,show es.length+1-2=es.length-1 by omega] using h

namespace InsertionLayout

def rejected (s : InsertionLayout) (y : ℕ) : CrossingLayout :=
  ⟨s.first,s.prefixEdges,1,1,y,s.suffixEdges⟩

theorem rejected_width (s : InsertionLayout) (y : ℕ) :
    (s.rejected y).colors = s.targetColors := by
  simp [rejected,CrossingLayout.colors,targetColors,List.append_assoc,List.cons_append,List.nil_append]

theorem rejected_rows (A : K) (s : InsertionLayout) (i y : ℕ) (hy : y≠s.prefixTree.colour) :
    rows A s.targetColors ((s.rejected y).state i) (.cap s.position)=[] := by
  have hp : s.position≠0 := by simp [position]
  have hx : (if 1<s.position then ((s.rejected y).state i).getD (s.position-2) 0 else s.targetColors.headD 0)=s.prefixTree.colour := by
    rw [prefixTree,chain_color]
    simpa only [position,rejected,CrossingLayout.state,targetColors,List.headD_cons,BinaryFusionTree.colour] using
      previous_at s.first s.prefixEdges (i::y::s.suffixEdges.map Prod.snd)
  have hiy : ((s.rejected y).state i).getD s.position 0=y := by
    simp [rejected,CrossingLayout.state,position]
  simp only [rows,if_neg hp,hx,hiy,if_neg hy]

theorem rejected_native (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (s : InsertionLayout) (i y : ℕ)
    (hi : TLCat.Adm s.prefixTree.colour 1 i ∧ TLCat.Adm i 1 y) (hy : y≠s.prefixTree.colour) :
    T.comp (T.cap s.sourceColors.sum s.prefixTree.width)
      (T.comp (T.eqH s.cupCast.symm) (Morse.basis T hδ (s.rejected y).root s.targetColors ((s.rejected y).state i)))=0 := by
  have hb := (s.rejected y).basis_nativeFamily T hδ hΔ i
  have hn := s.cap_nonreturning T D hδ A hA h4 hδA hΔ i y hi hy
  have hc := s.rejected_width y
  have hb' : Morse.basis T hδ (s.rejected y).root s.targetColors ((s.rejected y).state i)=
    T.comp (T.eqH s.target_width) ((s.rejected y).nativeFamily T hδ i) := by
    apply eq_of_heq
    have h1 := basis_heq T hδ (s.rejected y).root s.targetColors ((s.rejected y).state i)
      (by rw [← hc,(s.rejected y).serialTree_eq]; exact (s.rejected y).tree_root i)
      (by rw [← hc,(s.rejected y).serialTree_eq]; rw [(s.rejected y).tree_width i,hc])
    rw [← hc,(s.rejected y).serialTree_eq] at h1
    exact h1.trans (((s.rejected y).nativeFamily_tree T hδ hΔ i).trans (Spine.postcast_heq T s.target_width _).symm)
  calc
    _ = T.comp (T.eqH s.source_width)
      (T.comp (Spine.liftMap T (T.cap s.prefixTree.width s.prefixTree.width) s.suffixEdges)
        ((s.rejected y).nativeFamily T hδ i)) := by
      rw [hb',Spine.lift_cap T _ _ le_rfl]
      dsimp only [rejected,CrossingLayout.nativeFamily,CrossingLayout.prefixTree]
      simp only [← T.comp_assoc,T.eqH_comp_eqH]
      rw [T.eqH_cap]
      simp only [T.comp_assoc,T.eqH_comp_eqH]
      erw [← T.comp_assoc (T.eqH _) (T.eqH _),T.eqH_comp_eqH]
      rfl
    _ = 0 := by
      change T.comp (T.eqH s.source_width) (T.comp (Spine.liftMap T (T.cap s.prefixTree.width s.prefixTree.width) s.suffixEdges)
        ((Spine.ofEdges y (s.prefixTree.width+1+1) s.suffixEdges).context T
          (T.comp (T.wr (T.wr (s.prefixTree.eval T hδ))) (T.treeLeft s.prefixTree.colour 1 1 y i))))=0
      rw [hn,T.comp_zero]

end InsertionLayout
end
end JonesRec.SkeinUV.Serial

namespace JonesRec.SkeinUV.Serial.InsertionLayout
open JonesRec.TLC
noncomputable section
universe u
variable {K : Type*} [Field K]

theorem rejected_action_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (s : InsertionLayout) (i y : ℕ)
    (hi : TLCat.Adm s.prefixTree.colour 1 i ∧ TLCat.Adm i 1 y) (hy : y≠s.prefixTree.colour) :
    Frontier.denote (Morse.basis T hδ (s.rejected y).root s.capAction.output)
      (kernel A s.capAction.input s.capAction.event ((s.rejected y).state i)) =
    T.comp (s.capAction.code.eval T A)
      (Morse.basis T hδ (s.rejected y).root s.capAction.input ((s.rejected y).state i)) := by
  have hr : rows A s.capAction.input ((s.rejected y).state i) s.capAction.event=[] := by
    simpa [capAction,Morse.Action.input,Morse.Action.event,targetColors,position] using s.rejected_rows A i y hy
  rw [kernel,hr,Frontier.collect_nil,map_zero]
  symm
  convert s.rejected_native T D hδ A hA h4 hδA hΔ i y hi hy using 1 <;>
    simp [capAction,Morse.Action.input,Morse.Action.output,Morse.Action.code,Morse.Code.eval,
      sourceColors,targetColors,s.prefix_width,List.sum_append,List.sum_cons,T.comp_assoc] <;> rfl

end
end JonesRec.SkeinUV.Serial.InsertionLayout
#print axioms JonesRec.SkeinUV.Serial.InsertionLayout.rejected_action_sound
