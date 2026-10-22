import JonesRec.SkeinUV.SerialInsertionCompiler

/-! Layouts are recovered from tuple slices; they are not semantic assumptions. -/
namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC FusionSequence

theorem insertionLayout_exists (first : ℕ) (cs ns : List ℕ) (p : ℕ)
    (hlen : cs.length=ns.length) (hp : 1≤p) (hbound : p≤(first::cs).length) :
    ∃ s : InsertionLayout, s.sourceColors=first::cs ∧ s.sourceState=ns ∧ s.position=p := by
  let es := cs.zip ns
  let pre := es.take (p-1)
  let post := es.drop (p-1)
  have he : es=pre++post := (List.take_append_drop (p-1) es).symm
  have hpre : pre.length=p-1 := by
    simp only [pre,List.length_take]
    have hsize : es.length=cs.length := by simp [es,hlen]
    rw [hsize,Nat.min_eq_left (by simp only [List.length_cons] at hbound; omega)]
  let s : InsertionLayout := ⟨first,pre,post⟩
  refine ⟨s,?_,?_,?_⟩
  · have hc := (zip_recover cs ns hlen).1
    change es.map Prod.fst=cs at hc
    rw [he,List.map_append] at hc
    exact congrArg (List.cons first) hc
  · have hn := (zip_recover cs ns hlen).2
    change es.map Prod.snd=ns at hn
    rw [he,List.map_append] at hn
    exact hn
  · change pre.length+1=p
    omega

theorem chain_admissible_start (t : BinaryFusionTree) (es : List (ℕ × ℕ))
    (h : (ProductionTree.chain t es).Admissible) : t.Admissible := by
  induction es generalizing t with
  | nil => exact h
  | cons e es ih =>
    have hh := ih (.join e.2 t (.leaf e.1)) h
    exact hh.1

theorem CrossingLayout.local_admissible (s : CrossingLayout) (i : ℕ)
    (h : (Morse.serialTree s.colors (s.state i)).Admissible) :
    TLCat.Adm s.prefixTree.colour s.a i ∧ TLCat.Adm i s.b s.terminal := by
  rw [s.serialTree_eq] at h
  have hh := chain_admissible_start _ _ h
  change (s.prefixTree.Admissible ∧ True ∧ _) ∧ True ∧ _ at hh
  constructor <;> dsimp [TLCat.Adm]
  · exact ⟨hh.1.2.2.1,hh.1.2.2.2.1,hh.1.2.2.2.2.1,hh.1.2.2.2.2.2⟩
  · exact ⟨hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2⟩

end JonesRec.SkeinUV.Serial
#print axioms JonesRec.SkeinUV.Serial.insertionLayout_exists
#print axioms JonesRec.SkeinUV.Serial.CrossingLayout.local_admissible
