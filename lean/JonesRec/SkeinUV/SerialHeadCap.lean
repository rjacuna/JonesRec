import JonesRec.SkeinUV.SerialHeadCup

namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC FusionSequence
noncomputable section
universe u
variable {K : Type*} [Field K]

def capHead (z : ℕ) (es : List (ℕ × ℕ)) : PairLayout := ⟨1,1,z,es⟩
def capHeadAction (es : List (ℕ × ℕ)) : Morse.Action := .cap [] (es.map Prod.fst)

theorem cap_head_rejected (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (z : ℕ) (es : List (ℕ × ℕ)) (hz : z≠0) :
    Frontier.denote (Morse.basis T hδ (capHead z es).root (capHeadAction es).output)
      (kernel A (capHeadAction es).input (capHeadAction es).event (capHead z es).state) =
      T.comp ((capHeadAction es).code.eval T A)
        (Morse.basis T hδ (capHead z es).root (capHeadAction es).input (capHead z es).state) := by
  have hr : rows A (capHeadAction es).input (capHead z es).state (capHeadAction es).event=[] := by
    simp [rows,capHeadAction,capHead,PairLayout.state,Morse.Action.input,Morse.Action.event,hz]
  rw [kernel,hr,Frontier.collect_nil,map_zero]
  symm
  have hn := Spine.context_naturality T (T.cap 0 0) (T.Vg 1 1 z) es
  rw [T.cap_fundamental_ne D hδ hΔ z hz,map_zero] at hn
  have hw : FusionSequence.Spine.widthAfter 0 (es.map Prod.fst)=(es.map Prod.fst).sum := by
    simp [widthAfter_eq]
  have hb := (capHead z es).basis_native T hδ hΔ
  dsimp only [capHeadAction,Morse.Action.code,Morse.Action.input,Morse.Action.output,Morse.Code.eval,List.nil_append]
  rw [T.comp_assoc]
  change T.comp (T.cap (es.map Prod.fst).sum 0)
    (T.comp (T.eqH _) (Morse.basis T hδ (capHead z es).root (capHead z es).colors (capHead z es).state))=0
  dsimp only [PairLayout.root]
  calc
    _ = T.comp (T.eqH hw) (T.comp (Spine.liftMap T (T.cap 0 0) es) ((capHead z es).native T)) := by
      erw [hb,Spine.lift_cap T 0 0 le_rfl]
      simp only [← T.comp_assoc,T.eqH_comp_eqH]
      rw [T.eqH_cap]
      simp only [T.comp_assoc,T.eqH_comp_eqH]
      rfl
    _ = 0 := by
      change T.comp (T.eqH hw) (T.comp (Spine.liftMap T (T.cap 0 0) es)
        ((Spine.ofEdges z 2 es).context T (T.Vg 1 1 z)))=0
      rw [hn,T.comp_zero]

end
end JonesRec.SkeinUV.Serial
#print axioms JonesRec.SkeinUV.Serial.cap_head_rejected

namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC
noncomputable section
universe u
variable {K : Type*} [Field K]

theorem basis_empty (T : TLCat.{u} K) (hδ : T.δ ≠ 0) :
    Morse.basis T hδ 0 [] []=T.id 0 := by
  simp [Morse.basis,Morse.serialTree,BinaryFusionTree.colour,BinaryFusionTree.width,
    BinaryFusionTree.eval,T.eqH_self,T.id_comp,T.comp_id,TLCat.f,JW.f_zero]
  rfl

theorem cap_empty_sound (T : TLCat.{u} K) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) :
    Frontier.denote (Morse.basis T hδ 0 (capHeadAction []).output)
      (kernel A (capHeadAction []).input (capHeadAction []).event [0]) =
      T.comp ((capHeadAction []).code.eval T A) (Morse.basis T hδ 0 (capHeadAction []).input [0]) := by
  have hr : rows A (capHeadAction []).input [0] (capHeadAction []).event=[([],Engine.loop A 1)] := by
    simp [rows,capHeadAction,Morse.Action.input,Morse.Action.event]
  rw [kernel,hr,FuseLocal.denote_collect]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  change Engine.loop A 1 • Morse.basis T hδ 0 [] [] =
    T.comp (T.comp (T.cap 0 0) (T.eqH rfl)) (Morse.basis T hδ 0 [1,1] [0])
  rw [Morse.basis_initial T hδ 1 0 (fun k _ => hΔ k),basis_empty,
    T.eqH_self,T.comp_id,T.cap_fundamental_zero,loop_one T A hA h4 hδA]
  rfl

end
end JonesRec.SkeinUV.Serial
#print axioms JonesRec.SkeinUV.Serial.cap_empty_sound

namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC
noncomputable section
universe u
variable {K : Type*} [Field K]

theorem cup_empty_sound (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (A : K)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) :
    Frontier.denote (Morse.basis T hδ 0 (Morse.Action.cup [] []).output)
      (kernel A [] (.cup 0) []) =
    T.comp ((Morse.Action.cup [] []).code.eval T A) (Morse.basis T hδ 0 [] []) := by
  rw [kernel]
  change Frontier.denote (Morse.basis T hδ 0 [1,1]) (Frontier.collect [([0],1)]) = _
  rw [FuseLocal.denote_collect]
  change (1:K) • Morse.basis T hδ 0 [1,1] [0] + 0 = _
  rw [one_smul,add_zero]
  rw [Morse.basis_initial T hδ 1 0 (fun k _ => hΔ k),T.fundamental_vertex,basis_empty]
  change T.cup 0 0 = T.comp (T.comp (T.eqH rfl) (T.cup 0 0)) (T.id 0)
  rw [T.eqH_self,T.id_comp,T.comp_id]

end
end JonesRec.SkeinUV.Serial
#print axioms JonesRec.SkeinUV.Serial.cup_empty_sound
