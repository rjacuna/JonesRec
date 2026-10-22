import JonesRec.SkeinUV.SerialInvariant

namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC FusionSequence

namespace Chain

theorem zip_fst {x z : ℕ} {cs ns : List ℕ} (h : Chain x cs ns z) :
    (cs.zip ns).map Prod.fst=cs := (zip_recover cs ns h.length).1

theorem zip_snd {x z : ℕ} {cs ns : List ℕ} (h : Chain x cs ns z) :
    (cs.zip ns).map Prod.snd=ns := (zip_recover cs ns h.length).2

theorem zip_finish {x z : ℕ} {cs ns : List ℕ} (h : Chain x cs ns z) :
    FusionSequence.Spine.finish x (cs.zip ns)=z := by
  apply Chain.finish
  simpa only [h.zip_fst,h.zip_snd] using h

theorem prefix_colour {x z : ℕ} {cs ns : List ℕ} (h : Chain x cs ns z) :
    (ProductionTree.chain (.leaf x) (cs.zip ns)).colour=z :=
  (h.tree_admissible (.leaf x) rfl trivial).2

end Chain

theorem pair_cut {first a b root : ℕ} {pre post ns : List ℕ}
    (h : Valid root (first::(pre++a::b::post)) ns) :
    ∃ before after x i y, ns=before++i::y::after ∧ Chain first pre before x ∧
      TLCat.Adm x a i ∧ TLCat.Adm i b y ∧ Chain y post after root := by
  cases h with
  | cons hp =>
    obtain ⟨x,before,rest,he,hpre,hrest⟩ := hp.split
    cases hrest with
    | cons ha hb =>
      cases hb with
      | cons hb ht => exact ⟨before,_,x,_,_,he,hpre,ha,hb,ht⟩

theorem cup_cut {first root : ℕ} {pre post ns : List ℕ}
    (h : Valid root (first::(pre++post)) ns) :
    ∃ before after x, ns=before++after ∧ Chain first pre before x ∧ Chain x post after root := by
  cases h with
  | cons hp =>
    obtain ⟨x,before,after,he,hpre,hpost⟩ := hp.split
    exact ⟨before,after,x,he,hpre,hpost⟩

theorem row_case_of_valid {root : ℕ} (a : Morse.Action) (ns : List ℕ)
    (h : Valid root a.input ns) : RowCase root a ns := by
  cases a with
  | crossing left a b right sign =>
    cases left with
    | nil =>
      cases h with
      | cons path =>
        cases path with
        | @cons _ _ i _ _ after ha ht =>
          let s : PairLayout := ⟨a,b,i,right.zip after⟩
          have hr : s.root=root := ht.zip_finish
          have he : s.state=i::after := by simp [s,PairLayout.state,ht.zip_snd]
          have ha : s.action sign=.crossing [] a b right sign := by simp [s,PairLayout.action,ht.zip_fst]
          rw [← hr,← he,← ha]
          exact .head_crossing s sign
    | cons first pre =>
      obtain ⟨before,after,x,i,y,he,hp,ha,hb,ht⟩ := pair_cut h
      let s : CrossingLayout := ⟨first,pre.zip before,a,b,y,right.zip after⟩
      have hx : s.prefixTree.colour=x := hp.prefix_colour
      have hr : s.root=root := ht.zip_finish
      have hs : s.state i=ns := by simp [s,CrossingLayout.state,hp.zip_snd,ht.zip_snd,he]
      have hevent : s.action sign=.crossing (first::pre) a b right sign := by
        simp [s,CrossingLayout.action,hp.zip_fst,ht.zip_fst]
      rw [← hr,← hs,← hevent]
      exact .crossing s i sign (by simpa only [hx] using And.intro ha hb)
  | cup left right =>
    cases left with
    | nil =>
      cases right with
      | nil => cases h; exact .empty_cup
      | cons first cs =>
        cases h with
        | cons ht =>
          let s : HeadInsertion := ⟨first,cs.zip ns⟩
          have hr : s.root=root := ht.zip_finish
          have hs : s.source.sourceState=ns := by
            simp [s,HeadInsertion.source,InsertionLayout.sourceState,ht.zip_snd]
          have ha : s.cupAction=.cup [] (first::cs) := by
            simp [s,HeadInsertion.cupAction,HeadInsertion.source,InsertionLayout.sourceColors,ht.zip_fst]
          rw [← hr,← hs,← ha]
          exact .head_cup s
    | cons first pre =>
      obtain ⟨before,after,x,he,hp,ht⟩ := cup_cut h
      let s : InsertionLayout := ⟨first,pre.zip before,right.zip after⟩
      have hx : s.prefixTree.colour=x := hp.prefix_colour
      have hr : s.root=root := by simpa only [InsertionLayout.root,hx] using ht.zip_finish
      have hs : s.sourceState=ns := by simp [s,InsertionLayout.sourceState,hp.zip_snd,ht.zip_snd,he]
      have ha : s.cupAction=.cup (first::pre) right := by
        simp [s,InsertionLayout.cupAction,hp.zip_fst,ht.zip_fst]
      rw [← hr,← hs,← ha]
      exact .cup s
  | cap left right =>
    cases left with
    | nil =>
      cases h with
      | cons path =>
        cases path with
        | @cons _ _ i _ _ after hi ht =>
          by_cases hz : i=0
          · subst i
            cases right with
            | nil => cases ht; exact .empty_cap
            | cons c cs =>
              cases ht with
              | @cons _ _ j _ _ rest hj ht =>
                have hjc : j=c := by dsimp [TLCat.Adm] at hj; omega
                subst j
                let s : HeadInsertion := ⟨c,cs.zip rest⟩
                have hr : s.root=root := ht.zip_finish
                have hs : s.target.state 0=0::c::rest := by
                  simp [s,HeadInsertion.target,CrossingLayout.state,ht.zip_snd]
                have ha : s.capAction=.cap [] (c::cs) := by
                  simp [s,HeadInsertion.capAction,HeadInsertion.source,InsertionLayout.sourceColors,ht.zip_fst]
                rw [← hr,← hs,← ha]
                exact .head_cap s
          · have hr : (capHead i (right.zip after)).root=root := ht.zip_finish
            have hs : (capHead i (right.zip after)).state=i::after := by
              simp [capHead,PairLayout.state,ht.zip_snd]
            have ha : capHeadAction (right.zip after)=.cap [] right := by simp [capHeadAction,ht.zip_fst]
            rw [← hr,← hs,← ha]
            exact .rejected_head_cap i _ hz
    | cons first pre =>
      obtain ⟨before,after,x,i,y,he,hp,ha,hb,ht⟩ := pair_cut h
      let s : InsertionLayout := ⟨first,pre.zip before,right.zip after⟩
      have hx : s.prefixTree.colour=x := hp.prefix_colour
      have hevent : s.capAction=.cap (first::pre) right := by
        simp [s,InsertionLayout.capAction,hp.zip_fst,ht.zip_fst]
      by_cases hy : y=x
      · subst y
        have hr : s.root=root := by simpa only [InsertionLayout.root,hx] using ht.zip_finish
        have hs : s.targetState i=ns := by
          simp only [InsertionLayout.targetState,hx]
          simpa [s,hp.zip_snd,ht.zip_snd] using he.symm
        rw [← hr,← hs,← hevent]
        exact .cap s i (by simpa only [hx] using And.intro ha hb)
      · have hr : (s.rejected y).root=root := ht.zip_finish
        have hs : (s.rejected y).state i=ns := by
          simp [s,InsertionLayout.rejected,CrossingLayout.state,hp.zip_snd,ht.zip_snd,he]
        rw [← hr,← hs,← hevent]
        exact .rejected_cap s i y (by simpa only [hx] using And.intro ha hb) (by simpa only [hx] using hy)

end JonesRec.SkeinUV.Serial
#print axioms JonesRec.SkeinUV.Serial.row_case_of_valid
