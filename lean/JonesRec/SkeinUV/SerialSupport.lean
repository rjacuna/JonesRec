import JonesRec.SkeinUV.SerialAutomaticRows

namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC FusionSequence

lemma adm_swap {a b c : ℕ} (h : TLCat.Adm a b c) : TLCat.Adm b a c := by
  dsimp [TLCat.Adm] at *; omega
lemma adm_rotate {a b c : ℕ} (h : TLCat.Adm a b c) : TLCat.Adm c a b := by
  dsimp [TLCat.Adm] at *; omega

namespace Chain

theorem split_known {x z : ℕ} {cs ds ns ms : List ℕ} (hlen : cs.length=ns.length)
    (h : Chain x (cs++ds) (ns++ms) z) : ∃ y, Chain x cs ns y ∧ Chain y ds ms z := by
  induction cs generalizing x ns with
  | nil =>
    have hn : ns=[] := by simpa using hlen.symm
    subst ns
    exact ⟨x,.nil x,h⟩
  | cons c cs ih =>
    cases ns with
    | nil => simp at hlen
    | cons n ns =>
      cases h with
      | cons ha ht =>
        obtain ⟨y,hp,hq⟩ := ih (by simpa using hlen) ht
        exact ⟨y,.cons ha hp,hq⟩

theorem cut_edges {x z : ℕ} {es : List (ℕ × ℕ)} {cs ns : List ℕ}
    (h : Chain x (es.map Prod.fst++cs) (es.map Prod.snd++ns) z) :
    Chain x (es.map Prod.fst) (es.map Prod.snd) (ProductionTree.chain (.leaf x) es).colour ∧
      Chain (ProductionTree.chain (.leaf x) es).colour cs ns z := by
  obtain ⟨y,hp,hq⟩ := h.split_known (by simp)
  have he : (ProductionTree.chain (.leaf x) es).colour=y := by
    rw [chain_color]; exact hp.finish
  simpa only [he] using And.intro hp hq

end Chain

namespace CrossingLayout

theorem preserves (s : CrossingLayout) {root i j : ℕ}
    (h : Valid root s.colors (s.state i))
    (hj : TLCat.Adm s.prefixTree.colour s.b j ∧ TLCat.Adm s.a s.terminal j) :
    Valid root s.swapped.colors (s.state j) := by
  cases h with
  | cons path =>
    obtain ⟨hp,ht⟩ := path.cut_edges
    cases ht with
    | cons _ ht =>
      cases ht with
      | cons _ tail =>
        exact .cons (hp.append (.cons hj.1 (.cons (adm_rotate hj.2) tail)))

end CrossingLayout
namespace InsertionLayout

theorem cup_preserves (s : InsertionLayout) {root i : ℕ}
    (h : Valid root s.sourceColors s.sourceState) (hi : TLCat.Adm s.prefixTree.colour 1 i) :
    Valid root s.targetColors (s.targetState i) := by
  cases h with
  | cons path =>
    obtain ⟨hp,ht⟩ := path.cut_edges
    exact .cons (hp.append (.cons hi (.cons (adm_rotate (adm_swap hi)) ht)))

theorem cap_preserves (s : InsertionLayout) {root i : ℕ}
    (h : Valid root s.targetColors (s.targetState i)) : Valid root s.sourceColors s.sourceState := by
  cases h with
  | cons path =>
    obtain ⟨hp,ht⟩ := path.cut_edges
    cases ht with
    | cons _ ht =>
      cases ht with
      | cons _ tail => exact .cons (hp.append tail)

end InsertionLayout
namespace PairLayout

theorem preserves (s : PairLayout) {root : ℕ} (h : Valid root s.colors s.state) :
    Valid root s.swap.colors s.state := by
  cases h with
  | cons path =>
    cases path with
    | cons ha ht => exact .cons (.cons (adm_swap ha) ht)

end PairLayout
namespace HeadInsertion

theorem cup_preserves (s : HeadInsertion) {root : ℕ}
    (h : Valid root s.source.sourceColors s.source.sourceState) :
    Valid root s.cupAction.output (s.target.state 0) := by
  cases h with
  | cons path =>
    exact .cons (.cons (by decide : TLCat.Adm 1 1 0)
      (.cons (by dsimp [TLCat.Adm]; omega : TLCat.Adm 0 s.color s.color) path))

theorem cap_preserves (s : HeadInsertion) {root : ℕ}
    (h : Valid root s.capAction.input (s.target.state 0)) :
    Valid root s.capAction.output s.source.sourceState := by
  cases h with
  | cons path =>
    cases path with
    | cons _ path =>
      cases path with
      | cons _ tail => exact .cons tail

end HeadInsertion

noncomputable section
variable {K : Type*} [Field K]

theorem row_case_preserves {root : ℕ} {a : Morse.Action} {ns : List ℕ}
    (hc : RowCase root a ns) (hv : Valid root a.input ns) (A : K)
    (dest : List ℕ) (coef : K) (hd : (dest,coef) ∈ rows A a.input ns a.event) :
    Valid root a.output dest := by
  cases hc with
  | crossing s i sign hi =>
    have hin : (s.action sign).input=s.colors := by simp [CrossingLayout.action,Morse.Action.input,CrossingLayout.colors]
    have hout : (s.action sign).output=s.swapped.colors := by simp [CrossingLayout.action,Morse.Action.output,CrossingLayout.colors,CrossingLayout.swapped]
    have he : (s.action sign).event=.crossing s.position sign := by simp [CrossingLayout.action,Morse.Action.event,CrossingLayout.position,Nat.add_assoc]
    rw [hin,he,s.rows_eq] at hd
    obtain ⟨j,hj,heq⟩ := List.mem_map.mp hd
    cases heq
    rw [hout]
    exact s.preserves (hin ▸ hv) (FuseLocal.mem_integerCandidates _ _ _ _ _ |>.mp hj)
  | cup s =>
    have hin : s.cupAction.input=s.sourceColors := by simp [InsertionLayout.cupAction,Morse.Action.input,InsertionLayout.sourceColors]
    have hout : s.cupAction.output=s.targetColors := by simp [InsertionLayout.cupAction,Morse.Action.output,InsertionLayout.targetColors]
    have he : s.cupAction.event=.cup s.position := by simp [InsertionLayout.cupAction,Morse.Action.event,InsertionLayout.position]
    rw [hin,he,s.rows_cup] at hd
    obtain ⟨i,hi,heq⟩ := List.mem_map.mp hd
    cases heq
    rw [hout]
    exact s.cup_preserves (hin ▸ hv) ((FuseLocal.mem_integerCandidates _ _ _ _ _).mp hi).1
  | cap s i hi =>
    have hin : s.capAction.input=s.targetColors := by simp [InsertionLayout.capAction,Morse.Action.input,InsertionLayout.targetColors]
    have hout : s.capAction.output=s.sourceColors := by simp [InsertionLayout.capAction,Morse.Action.output,InsertionLayout.sourceColors]
    have he : s.capAction.event=.cap s.position := by simp [InsertionLayout.capAction,Morse.Action.event,InsertionLayout.position]
    rw [hin,he,s.rows_cap] at hd
    have hh : dest=s.sourceState := (Prod.mk.inj (List.mem_singleton.mp hd)).1
    subst dest
    rw [hout]
    exact s.cap_preserves (hin ▸ hv)
  | head_crossing s sign =>
    have hin : (s.action sign).input=s.colors := rfl
    have hout : (s.action sign).output=s.swap.colors := rfl
    have hh : dest=s.state := by
      simpa [rows,PairLayout.action,Morse.Action.input,Morse.Action.event,PairLayout.colors] using congrArg Prod.fst (by simpa [rows,PairLayout.action,Morse.Action.input,Morse.Action.event,PairLayout.colors] using hd : (dest,coef)=(s.state,Engine.twist A s.a s.b (s.state.getD 0 0) sign))
    subst dest
    rw [hout]
    exact s.preserves (hin ▸ hv)
  | head_cup s =>
    simp [rows,HeadInsertion.cupAction,Morse.Action.input,Morse.Action.event,HeadInsertion.source,
      InsertionLayout.sourceColors] at hd
    rcases hd with ⟨rfl,_⟩
    exact s.cup_preserves hv
  | head_cap s =>
    simp [rows,HeadInsertion.capAction,Morse.Action.input,Morse.Action.event,HeadInsertion.source,
      HeadInsertion.target,InsertionLayout.sourceColors,CrossingLayout.state] at hd
    rcases hd with ⟨rfl,_⟩
    exact s.cap_preserves hv
  | rejected_cap s i y hi hy =>
    have hin : s.capAction.input=s.targetColors := by simp [InsertionLayout.capAction,Morse.Action.input,InsertionLayout.targetColors]
    have he : s.capAction.event=.cap s.position := by simp [InsertionLayout.capAction,Morse.Action.event,InsertionLayout.position]
    rw [hin,he,s.rejected_rows A i y hy] at hd
    contradiction
  | rejected_head_cap z es hz =>
    simp [rows,capHeadAction,capHead,PairLayout.state,Morse.Action.input,Morse.Action.event,hz] at hd
  | empty_cap =>
    simp [rows,capHeadAction,Morse.Action.input,Morse.Action.event] at hd
    rcases hd with ⟨rfl,_⟩
    exact .empty
  | empty_cup =>
    simp [rows,Morse.Action.input,Morse.Action.event] at hd
    rcases hd with ⟨rfl,_⟩
    exact .cons (.cons (by decide) (.nil 0))

theorem kernel_preserves (A : K) (root : ℕ) (a : Morse.Action) (ns : List ℕ)
    (h : Valid root a.input ns) {dest : List ℕ} (hd : dest ∈ (kernel A a.input a.event ns).support) :
    Valid root a.output dest := by
  obtain ⟨coef,hc⟩ := FuseLocal.collect_support _ _ hd
  exact row_case_preserves (row_case_of_valid a ns h) h A dest coef hc

end
end JonesRec.SkeinUV.Serial
#print axioms JonesRec.SkeinUV.Serial.kernel_preserves
