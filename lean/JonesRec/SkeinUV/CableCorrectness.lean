import JonesRec.SkeinUV.MorseObservation
import JonesRec.TL.ProjectedCupSlide

/-! Sparse cable programs denote their complete native compositions.

The support invariant is propagated automatically and arbitrary-colour caps
are covered at the head, in the interior, and when their channel is rejected.
`Pieces.observation_serial` identifies the literal marked network with the
unfused sparse serial contraction. It does not yet identify that contraction
with `Producer.cableColumns`' fused diagonal norm/eigenvalue readout.
-/
namespace JonesRec.SkeinUV.Morse.Cable
open JonesRec.TLC JonesRec.SkeinUV.Serial
noncomputable section
universe u
variable {K : Type*} [Field K]

namespace Padding
variable (T : TLCat.{u} K)

theorem lift_eq {N M : ℕ} (f : T.Hom N M) (es : List (ℕ × ℕ)) :
    Serial.Spine.liftMap T f es =
      T.comp (T.eqH (by rw [Serial.widthAfter_eq]))
        (T.comp (T.wrn (es.map Prod.fst).sum f)
          (T.eqH (by rw [Serial.widthAfter_eq]))) := by
  induction es generalizing N M with
  | nil =>
    change f = T.comp (T.eqH rfl) (T.comp f (T.eqH rfl))
    rw [T.eqH_self,T.id_comp,T.eqH_self,T.comp_id]
  | cons e es ih =>
    change Serial.Spine.liftMap T (T.wrn e.1 f) es = _
    rw [ih,T.wrnn_as_wrn]
    simp only [List.map_cons,List.sum_cons,T.comp_assoc,T.eqH_comp_eqH_assoc,T.eqH_comp_eqH]
    rfl

theorem cap_eval (D : T.Dagger) (A : K) (a : ℕ) (left : List ℕ)
    (es : List (ℕ × ℕ)) (N : ℕ) (hN : left.sum=N) :
    T.comp ((Action.cap left a (es.map Prod.fst)).native T D A)
      (T.eqH (by simp [Action.input,Serial.widthAfter_eq,List.sum_append]; omega :
        FusionSequence.Spine.widthAfter (N+a+a) (es.map Prod.fst) = (Action.cap left a (es.map Prod.fst)).input.sum)) =
    T.comp (T.eqH (by simp [Action.output,Serial.widthAfter_eq,List.sum_append,hN]))
      (Serial.Spine.liftMap T (T.cableCap D a N) es) := by
  subst N
  rw [lift_eq]
  simp only [Action.native,T.comp_assoc,T.eqH_comp_eqH_assoc,T.eqH_comp_eqH]

end Padding
namespace Cap

def input (s : InsertionLayout) (a y : ℕ) : CrossingLayout :=
  ⟨s.first,s.prefixEdges,a,a,y,s.suffixEdges⟩

def action (s : InsertionLayout) (a : ℕ) : Action :=
  .cap (s.first::s.prefixEdges.map Prod.fst) a (s.suffixEdges.map Prod.fst)

theorem bridge (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : K) (hΔ : ∀ k, JW.Δ T.δ k≠0) (s : InsertionLayout) (a y i : ℕ) :
    T.comp ((action s a).native T D A)
      (Morse.basis T hδ (input s a y).root (input s a y).colors ((input s a y).state i)) =
    T.comp (T.eqH s.source_width)
      (T.comp (Serial.Spine.liftMap T (T.cableCap D a s.prefixTree.width) s.suffixEdges)
        ((input s a y).nativeFamily T hδ i)) := by
  rw [(input s a y).basis_nativeFamily T hδ hΔ i]
  have hp : (s.first::s.prefixEdges.map Prod.fst).sum=s.prefixTree.width := by
    simp only [List.sum_cons]; exact s.prefix_width.symm
  have he := Padding.cap_eval T D A a (s.first::s.prefixEdges.map Prod.fst) s.suffixEdges s.prefixTree.width hp
  change T.comp ((action s a).native T D A)
    (T.comp (T.eqH (input s a y).width_eq) ((input s a y).nativeFamily T hδ i)) = _
  rw [←T.comp_assoc ((action s a).native T D A)]
  erw [he,T.comp_assoc]
  rfl

theorem matrix (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (s : InsertionLayout) (a i : ℕ)
    (hi : TLCat.Adm s.prefixTree.colour a i ∧ TLCat.Adm i a s.prefixTree.colour) :
    T.comp ((action s a).native T D A)
      (Morse.basis T hδ s.root (input s a s.prefixTree.colour).colors
        ((input s a s.prefixTree.colour).state i)) =
      (Engine.recouple A s.prefixTree.colour a i a s.prefixTree.colour 0*Engine.loop A a) •
        Morse.basis T hδ s.root s.sourceColors s.sourceState := by
  erw [bridge T D hδ A hΔ s a s.prefixTree.colour i,s.basis_source T hδ hΔ]
  change T.comp (T.eqH s.source_width)
    (T.comp (Serial.Spine.liftMap T (T.cableCap D a s.prefixTree.width) s.suffixEdges)
      ((Serial.Spine.ofEdges s.prefixTree.colour (s.prefixTree.width+a+a) s.suffixEdges).context T
        (T.comp (T.wrn a (T.wrn a (s.prefixTree.eval T hδ)))
          (T.treeLeft s.prefixTree.colour a a s.prefixTree.colour i)))) = _
  rw [T.cableCap_context D hδ A hA h4 hδA hΔ s.prefixTree s.suffixEdges a i hi,
    T.comp_smul_right]
  rfl

theorem rejected (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (s : InsertionLayout) (a i y : ℕ)
    (hi : TLCat.Adm s.prefixTree.colour a i ∧ TLCat.Adm i a y) (hy : y≠s.prefixTree.colour) :
    T.comp ((action s a).native T D A)
      (Morse.basis T hδ (input s a y).root (input s a y).colors ((input s a y).state i)) = 0 := by
  rw [bridge T D hδ A hΔ]
  change T.comp (T.eqH s.source_width)
    (T.comp (Serial.Spine.liftMap T (T.cableCap D a s.prefixTree.width) s.suffixEdges)
      ((Serial.Spine.ofEdges y (s.prefixTree.width+a+a) s.suffixEdges).context T
        (T.comp (T.wrn a (T.wrn a (s.prefixTree.eval T hδ)))
          (T.treeLeft s.prefixTree.colour a a y i)))) = _
  rw [T.cableCap_context_rejected D hδ A hA h4 hδA hΔ s.prefixTree s.suffixEdges a i y hi hy,
    T.comp_zero]
  rfl

theorem rows (A : K) (s : InsertionLayout) (a i y : ℕ) :
    Serial.rows A (input s a y).colors ((input s a y).state i) (action s a).event =
      if y=s.prefixTree.colour then
        [(s.sourceState,Engine.recouple A s.prefixTree.colour a i a s.prefixTree.colour 0*Engine.loop A a)]
      else [] := by
  have hx := previous_at s.first s.prefixEdges (i::y::s.suffixEdges.map Prod.snd)
  have hd : (((input s a y).state i).take (s.prefixEdges.length))=s.prefixEdges.map Prod.snd := by
    simp [input,CrossingLayout.state]
  have ht : (((input s a y).state i).drop (s.prefixEdges.length+2))=s.suffixEdges.map Prod.snd := by
    simp [input,CrossingLayout.state,List.drop_append]
  simp only [action,Action.event,List.length_cons,List.length_map,Serial.rows,
    show s.prefixEdges.length+1≠0 by omega,if_false]
  have hprev : (if 1<s.prefixEdges.length+1 then
    ((input s a y).state i).getD (s.prefixEdges.length+1-2) 0 else
    (input s a y).colors.headD 0)=s.prefixTree.colour := by
    rw [InsertionLayout.prefixTree,chain_color]
    exact hx
  rw [hprev]
  have hz : (s.prefixEdges.map Prod.snd).drop (s.prefixEdges.length+2)=[] :=
    List.drop_eq_nil_of_le (by simp)
  simp [input,CrossingLayout.colors,CrossingLayout.state,InsertionLayout.sourceState,Nat.add_assoc,List.drop_append,hz]

theorem sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (s : InsertionLayout) (a i y : ℕ)
    (hi : TLCat.Adm s.prefixTree.colour a i ∧ TLCat.Adm i a y) :
    Frontier.denote (Morse.basis T hδ (input s a y).root (action s a).output)
      (Serial.kernel A (action s a).input (action s a).event ((input s a y).state i)) =
    T.comp ((action s a).native T D A)
      (Morse.basis T hδ (input s a y).root (action s a).input ((input s a y).state i)) := by
  have hc : (action s a).input=(input s a y).colors := by
    simp [action,input,Action.input,CrossingLayout.colors,List.cons_append]
  change Frontier.denote (Morse.basis T hδ (input s a y).root s.sourceColors)
    (Serial.kernel A (input s a y).colors (action s a).event ((input s a y).state i)) = _
  rw [Serial.kernel,rows]
  by_cases hy : y=s.prefixTree.colour
  · subst y
    rw [if_pos rfl,FuseLocal.denote_collect]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact (matrix T D hδ A hA h4 hδA hΔ s a i hi).symm
  · rw [if_neg hy,Frontier.collect_nil,map_zero]
    exact (rejected T D hδ A hA h4 hδA hΔ s a i y hi hy).symm

theorem head_bridge (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : K) (hΔ : ∀ k, JW.Δ T.δ k≠0) (a z : ℕ) (es : List (ℕ × ℕ)) :
    T.comp ((Action.cap [] a (es.map Prod.fst)).native T D A)
      (Morse.basis T hδ (PairLayout.root ⟨a,a,z,es⟩)
        (PairLayout.colors ⟨a,a,z,es⟩) (PairLayout.state ⟨a,a,z,es⟩)) =
    T.comp (T.eqH (by simp [Serial.widthAfter_eq,Action.output]))
      (T.comp (Serial.Spine.liftMap T (T.cableCap D a 0) es)
        ((Serial.Spine.ofEdges z (0+a+a) es).context T
          (T.comp (T.eqH (by omega : a+a=0+a+a)) (T.Vg a a z)))) := by
  rw [PairLayout.basis_native T hδ hΔ]
  rw [Serial.Spine.context_cast,Padding.lift_eq]
  simp only [Action.native,Action.input,Action.output,List.nil_append,List.sum_nil,
    T.comp_assoc,T.eqH_comp_eqH_assoc]
  dsimp only [PairLayout.native,PairLayout.colors,Action.output,Action.input,List.sum_cons,List.sum_nil] at *
  congr 1
  congr 1
  erw [←T.comp_assoc (T.eqH _),T.eqH_comp_eqH]
  rfl

theorem head_rejected (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : K) (hΔ : ∀ k, JW.Δ T.δ k≠0) (a z : ℕ) (es : List (ℕ × ℕ)) (hz : z≠0) :
    T.comp ((Action.cap [] a (es.map Prod.fst)).native T D A)
      (Morse.basis T hδ (PairLayout.root ⟨a,a,z,es⟩)
        (PairLayout.colors ⟨a,a,z,es⟩) (PairLayout.state ⟨a,a,z,es⟩)) = 0 := by
  rw [head_bridge T D hδ A hΔ,Serial.Spine.context_naturality,
    T.cableCap_head_rejected D hδ hΔ a z hz,map_zero,T.comp_zero]
  rfl

theorem head_zero (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (a : ℕ) (es : List (ℕ × ℕ)) :
    T.comp ((Action.cap [] a (es.map Prod.fst)).native T D A)
      (Morse.basis T hδ (PairLayout.root ⟨a,a,0,es⟩)
        (PairLayout.colors ⟨a,a,0,es⟩) (PairLayout.state ⟨a,a,0,es⟩)) =
    Engine.loop A a • T.comp (T.eqH (by simp [Serial.widthAfter_eq,Action.output]))
      ((Serial.Spine.ofEdges 0 0 es).context T (T.id 0)) := by
  rw [head_bridge T D hδ A hΔ,Serial.Spine.context_naturality,
    T.cableCap_head D hδ A hA h4 hδA hΔ a,map_smul,T.comp_smul_right]
  rfl

theorem unit_tail (T : TLCat.{u} K) (hδ : T.δ≠0) (hΔ : ∀ k, JW.Δ T.δ k≠0)
    (c : ℕ) (es : List (ℕ × ℕ)) :
    T.comp (T.eqH (by simp [Serial.widthAfter_eq,InsertionLayout.sourceColors]))
      ((Serial.Spine.ofEdges 0 0 ((c,c)::es)).context T (T.id 0)) =
      Morse.basis T hδ (InsertionLayout.root ⟨c,[],es⟩)
        (InsertionLayout.sourceColors ⟨c,[],es⟩) (InsertionLayout.sourceState ⟨c,[],es⟩) := by
  rw [InsertionLayout.basis_source T hδ hΔ]
  change T.comp (T.eqH _)
    ((Serial.Spine.ofEdges c (0+c) es).context T
      (T.comp (T.wrn c (T.id 0)) (T.Vg 0 c c))) = _
  rw [T.wrn_id,T.id_comp]
  have hv := T.Vg_zero_self c (fun k _ => hΔ k)
  have hc := Serial.Spine.context_cast T (Nat.zero_add c) (T.Vg 0 c c) es
  rw [hv] at hc
  change T.comp (T.eqH _) _ = T.comp (T.eqH _) ((Serial.Spine.ofEdges c c es).context T (T.f c c))
  rw [hc,←T.comp_assoc,T.eqH_comp_eqH]


theorem head_unit_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (a : ℕ) :
    Frontier.denote (Morse.basis T hδ 0 (Action.cap [] a []).output)
      (Serial.kernel A (Action.cap [] a []).input (Action.cap [] a []).event [0]) =
    T.comp ((Action.cap [] a []).native T D A)
      (Morse.basis T hδ 0 (Action.cap [] a []).input [0]) := by
  have hn := head_zero T D hδ A hA h4 hδA hΔ a []
  dsimp only [PairLayout.root,PairLayout.colors,PairLayout.state,FusionSequence.Spine.finish,
    Serial.Spine.ofEdges,FusionSequence.Spine.context,Action.output,List.map_nil,LinearMap.id_apply] at hn
  erw [T.eqH_self,T.id_comp] at hn
  change Frontier.denote (Morse.basis T hδ 0 []) (Frontier.collect [([],Engine.loop A a)]) = _
  rw [FuseLocal.denote_collect]
  change Engine.loop A a • Morse.basis T hδ 0 [] [] + 0 = _
  rw [add_zero,Serial.basis_empty]
  exact hn.symm

theorem head_cont_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (a c : ℕ) (es : List (ℕ × ℕ)) :
    Frontier.denote (Morse.basis T hδ (InsertionLayout.root ⟨c,[],es⟩)
      (Action.cap [] a (c::es.map Prod.fst)).output)
      (Serial.kernel A (Action.cap [] a (c::es.map Prod.fst)).input
        (Action.cap [] a (c::es.map Prod.fst)).event (0::c::es.map Prod.snd)) =
    T.comp ((Action.cap [] a (c::es.map Prod.fst)).native T D A)
      (Morse.basis T hδ (InsertionLayout.root ⟨c,[],es⟩)
        (Action.cap [] a (c::es.map Prod.fst)).input (0::c::es.map Prod.snd)) := by
  have hn := head_zero T D hδ A hA h4 hδA hΔ a ((c,c)::es)
  erw [unit_tail T hδ hΔ] at hn
  change Frontier.denote (Morse.basis T hδ (InsertionLayout.root ⟨c,[],es⟩) (c::es.map Prod.fst))
    (Frontier.collect [(es.map Prod.snd,Engine.loop A a)]) = _
  rw [FuseLocal.denote_collect]
  change Engine.loop A a • Morse.basis T hδ (InsertionLayout.root ⟨c,[],es⟩)
    (c::es.map Prod.fst) (es.map Prod.snd) + 0 = _
  rw [add_zero]
  exact hn.symm

theorem head_bad_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : K) (hΔ : ∀ k, JW.Δ T.δ k≠0) (a z : ℕ) (es : List (ℕ × ℕ)) (hz : z≠0) :
    Frontier.denote (Morse.basis T hδ (PairLayout.root ⟨a,a,z,es⟩)
      (Action.cap [] a (es.map Prod.fst)).output)
      (Serial.kernel A (Action.cap [] a (es.map Prod.fst)).input
        (Action.cap [] a (es.map Prod.fst)).event (z::es.map Prod.snd)) =
    T.comp ((Action.cap [] a (es.map Prod.fst)).native T D A)
      (Morse.basis T hδ (PairLayout.root ⟨a,a,z,es⟩)
        (Action.cap [] a (es.map Prod.fst)).input (z::es.map Prod.snd)) := by
  have hm : Serial.rows A (a::a::es.map Prod.fst) (z::es.map Prod.snd) (.cap 0)=[] := by
    simp [Serial.rows,hz]
  change Frontier.denote _ (Frontier.collect (Serial.rows A (a::a::es.map Prod.fst) (z::es.map Prod.snd) (.cap 0))) = _
  rw [hm,Frontier.collect_nil,map_zero]
  exact (head_rejected T D hδ A hΔ a z es hz).symm

theorem head_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (root a : ℕ) (right ns : List ℕ)
    (hv : Serial.Valid root (a::a::right) ns) :
    Frontier.denote (Morse.basis T hδ root (Action.cap [] a right).output)
      (Serial.kernel A (Action.cap [] a right).input (Action.cap [] a right).event ns) =
    T.comp ((Action.cap [] a right).native T D A)
      (Morse.basis T hδ root (Action.cap [] a right).input ns) := by
  cases hv with
  | cons path =>
    cases path with
    | @cons _ _ i _ _ after hi ht =>
      by_cases hz : i=0
      · subst i
        cases right with
        | nil => cases ht; exact head_unit_sound T D hδ A hA h4 hδA hΔ a
        | cons c cs =>
          cases ht with
          | @cons _ _ j _ _ rest hj tail =>
            have hjc : j=c := by dsimp [TLCat.Adm] at hj; omega
            subst j
            let s : InsertionLayout := ⟨c,[],cs.zip rest⟩
            have hr : s.root=root := tail.zip_finish
            have hc : (Action.cap [] a (c::(cs.zip rest).map Prod.fst))=Action.cap [] a (c::cs) := by rw [tail.zip_fst]
            have hs : (0::c::(cs.zip rest).map Prod.snd)=(0::c::rest) := by rw [tail.zip_snd]
            rw [←hr,←hc,←hs]
            exact head_cont_sound T D hδ A hA h4 hδA hΔ a c (cs.zip rest)
      · let s : PairLayout := ⟨a,a,i,right.zip after⟩
        have hr : s.root=root := ht.zip_finish
        have hc : (Action.cap [] a ((right.zip after).map Prod.fst))=Action.cap [] a right := by rw [ht.zip_fst]
        have hs : (i::(right.zip after).map Prod.snd)=i::after := by rw [ht.zip_snd]
        rw [←hr,←hc,←hs]
        exact head_bad_sound T D hδ A hΔ a i (right.zip after) hz

end Cap
theorem action_row_correct (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (root : ℕ) (a : Action) (ns : List ℕ)
    (hv : Serial.Valid root a.input ns) :
    Frontier.denote (Morse.basis T hδ root a.output) (Serial.kernel A a.input a.event ns) =
    T.comp (a.native T D A) (Morse.basis T hδ root a.input ns) := by
  cases a with
  | ordinary a =>
    exact Serial.row_sound T D hδ A hA h4 hδA hΔ (Serial.row_case_of_valid a ns hv)
  | cap left color right =>
    cases left with
    | nil => exact Cap.head_sound T D hδ A hA h4 hδA hΔ root color right ns hv
    | cons first pre =>
      obtain ⟨before,after,x,i,y,he,hp,ha,hb,ht⟩ := Serial.pair_cut hv
      let s : InsertionLayout := ⟨first,pre.zip before,right.zip after⟩
      have hx : s.prefixTree.colour=x := hp.prefix_colour
      have hr : (Cap.input s color y).root=root := ht.zip_finish
      have hs : (Cap.input s color y).state i=ns := by
        simp [s,Cap.input,CrossingLayout.state,hp.zip_snd,ht.zip_snd,he]
      have hevent : Cap.action s color=.cap (first::pre) color right := by
        simp [s,Cap.action,hp.zip_fst,ht.zip_fst]
      rw [←hr,←hs,←hevent]
      exact Cap.sound T D hδ A hA h4 hδA hΔ s color i y
        (by simpa only [hx] using And.intro ha hb)

theorem step_correct (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (root : ℕ) {before : List ℕ} {e : Event}
    (st : Step before e) (f : List ℕ →₀ K) (hv : Serial.AdmissibleFrontier root before f) :
    Morse.frontierValue T hδ root st.after (Serial.step A before e f) =
    T.comp (st.native T D A) (Morse.frontierValue T hδ root before f) := by
  rcases st with ⟨a,ha,he⟩
  subst before e
  simp only [Step.native,T.eqH_self,T.comp_id]
  let L := (Frontier.denote (Morse.basis T hδ root a.output)).comp (Serial.step A a.input a.event)
  let R := (T.compL (a.native T D A)).comp (Frontier.denote (Morse.basis T hδ root a.input))
  change L f=R f
  rw [FuseLocal.linear_expansion L f,FuseLocal.linear_expansion R f]
  apply Finset.sum_congr rfl
  intro ns hns
  apply congrArg (fun v => f ns • v)
  change Frontier.denote (Morse.basis T hδ root a.output)
    (Serial.step A a.input a.event (Finsupp.single ns 1)) =
    T.comp (a.native T D A) (Frontier.denote (Morse.basis T hδ root a.input) (Finsupp.single ns 1))
  simp only [Serial.step,Frontier.step,Finsupp.linearCombination_single,one_smul,
    Frontier.denote,Finsupp.linearCombination_single]
  exact action_row_correct T D hδ A hA h4 hδA hΔ root a ns (hv ns hns)

/-- Complete sparse/native correspondence, including every arbitrary-color
cap and all sparse collisions. Only initial admissibility is required. -/
theorem Program.run_correct (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (root : ℕ) {before after : List ℕ} {events : List Event}
    (p : Program before events after) (f : List ℕ →₀ K)
    (hv : Serial.AdmissibleFrontier root before f) :
    Morse.frontierValue T hδ root after (run A p f) =
    T.comp (p.native T D A) (Morse.frontierValue T hδ root before f) := by
  induction p generalizing f with
  | nil => exact (T.id_comp _).symm
  | cons st accepted tail ih =>
    rw [run,ih _ (by
      have h := action_preserves A root st.action f
      simpa only [Step.after,st.input_eq,st.event_eq] using h
        (by simpa only [st.input_eq] using hv)),step_correct T D hδ A hA h4 hδA hΔ root st f hv]
    exact (T.comp_assoc _ _ _).symm

/-- Both complete serial halves, with any actual marked boundary map between
them, are the categorical contraction of the compiled source. -/
theorem Pieces.contract_correct (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) {a : ℕ} {events : List Event}
    (p : Pieces [a,a] events) (root : ℕ) (hr : TLCat.Adm a a root)
    (mark : T.End p.boundary.sum) :
    T.comp (D.dag (Morse.frontierValue T hδ root p.boundary (run A p.right (Finsupp.single [root] 1))))
      (T.comp mark (Morse.frontierValue T hδ root p.boundary (run A p.left (Finsupp.single [root] 1)))) =
    T.comp (D.dag (T.Vg a a root))
      (T.comp (p.exterior T D A) (T.comp mark (T.comp (p.prefixMap T D A) (T.Vg a a root)))) := by
  rw [p.left.run_correct T D hδ A hA h4 hδA hΔ root _ (Serial.initial_admissible a root hr),
    p.right.run_correct T D hδ A hA h4 hδA hΔ root _ (Serial.initial_admissible a root hr),
    Morse.frontierValue_initial T hδ a root (fun k _ => hΔ k),D.dag_comp,T.comp_assoc]
  rfl


/-- The complete marked categorical observation equals the contraction of
both sparse serial computations, at every meridian power and framing. -/
theorem Pieces.observation_serial (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : Kˣ) (h4 : (A:K)^(2:ℤ)-(A:K)^(-2:ℤ)≠0) (hδA : T.HδB (A:K))
    (hΔ : ∀ k, JW.Δ T.δ k≠0) {a : ℕ} {events : List Event}
    (p : Pieces [a,a] events) (root : ℕ) (hr : TLCat.Adm a a root) (framing : ℤ) (j : ℕ) :
    p.observation T D A root framing j =
      Framing.factor A framing * T.tr root
        (T.comp (D.dag (Morse.frontierValue T hδ root p.boundary
          (run (A:K) p.right (Finsupp.single [root] 1))))
          (T.comp ((p.markedCode j).eval T (A:K))
            (Morse.frontierValue T hδ root p.boundary
              (run (A:K) p.left (Finsupp.single [root] 1))))) /
        Engine.theta (A:K) a a root := by
  rw [p.contract_correct T D hδ (A:K) (Units.ne_zero A) h4 hδA hΔ root hr]
  simp only [Pieces.observation,Pieces.inserted]
  erw [T.comp_assoc,T.comp_assoc]


end
end JonesRec.SkeinUV.Morse.Cable

#print axioms JonesRec.SkeinUV.Morse.Cable.Program.run_correct
#print axioms JonesRec.SkeinUV.Morse.Cable.Pieces.contract_correct

#print axioms JonesRec.SkeinUV.Morse.Cable.Pieces.observation_serial
