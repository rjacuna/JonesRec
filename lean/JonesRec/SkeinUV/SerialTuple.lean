import JonesRec.SkeinUV.SerialContext
import JonesRec.SkeinUV.CompiledFrontier

/-! Exact tuple slices and native prefix/suffix maps for serial crossings. -/
namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC
open FusionSequence
noncomputable section
universe u
variable {K : Type*} [Field K]

namespace Spine

def ofEdges (root width : ℕ) : (edges : List (ℕ × ℕ)) →
    FusionSequence.Spine root width (FusionSequence.Spine.finish root edges)
      (FusionSequence.Spine.widthAfter width (edges.map Prod.fst))
  | [] => .nil root width
  | (c,z)::rest => .cons c z (ofEdges z (width+c) rest)

end Spine

theorem chain_append (t : BinaryFusionTree) (xs ys : List (ℕ × ℕ)) :
    ProductionTree.chain t (xs++ys) = ProductionTree.chain (ProductionTree.chain t xs) ys := by
  simp only [ProductionTree.chain,List.foldl_append]

theorem zip_projections (xs : List (ℕ × ℕ)) : (xs.map Prod.fst).zip (xs.map Prod.snd) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa using congrArg (List.cons x) ih

theorem zip_projections_append (xs : List (ℕ × ℕ)) (cs ns : List ℕ) :
    ((xs.map Prod.fst)++cs).zip ((xs.map Prod.snd)++ns) = xs++cs.zip ns := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa using congrArg (List.cons x) ih

theorem chain_color (t : BinaryFusionTree) (xs : List (ℕ × ℕ)) :
    (ProductionTree.chain t xs).colour = FusionSequence.Spine.finish t.colour xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => exact ih (.join x.2 t (.leaf x.1))

theorem chain_width (t : BinaryFusionTree) (xs : List (ℕ × ℕ)) :
    (ProductionTree.chain t xs).width = FusionSequence.Spine.widthAfter t.width (xs.map Prod.fst) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => exact ih (.join x.2 t (.leaf x.1))

theorem chain_eval (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0)
    (t : BinaryFusionTree) (xs : List (ℕ × ℕ)) :
    HEq ((ProductionTree.chain t xs).eval T hδ)
      ((Spine.ofEdges t.colour t.width xs).context T (t.eval T hδ)) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    change HEq ((ProductionTree.chain (.join x.2 t (.leaf x.1)) xs).eval T hδ)
      ((Spine.ofEdges x.2 (t.width+x.1) xs).context T
        (T.comp (T.wrn x.1 (t.eval T hδ)) (T.Vg t.colour x.1 x.2)))
    have h := ih (.join x.2 t (.leaf x.1))
    rw [FusionSequence.eval_append_leaf T hδ t x.1 x.2 hΔ] at h
    exact h

structure CrossingLayout where
  first : ℕ
  prefixEdges : List (ℕ × ℕ)
  a : ℕ
  b : ℕ
  terminal : ℕ
  suffixEdges : List (ℕ × ℕ)
  deriving DecidableEq

namespace CrossingLayout

def prefixTree (s : CrossingLayout) := ProductionTree.chain (.leaf s.first) s.prefixEdges
def colors (s : CrossingLayout) := s.first :: (s.prefixEdges.map Prod.fst ++ s.a::s.b::s.suffixEdges.map Prod.fst)
def state (s : CrossingLayout) (i : ℕ) := s.prefixEdges.map Prod.snd ++ (i::s.terminal::s.suffixEdges.map Prod.snd)
def position (s : CrossingLayout) := s.prefixEdges.length+2

def tree (s : CrossingLayout) (i : ℕ) :=
  ProductionTree.chain (.join s.terminal (.join i s.prefixTree (.leaf s.a)) (.leaf s.b)) s.suffixEdges

theorem serialTree_eq (s : CrossingLayout) (i : ℕ) :
    Morse.serialTree s.colors (s.state i) = s.tree i := by
  simp only [colors,state,Morse.serialTree,List.singleton_append,List.append_assoc]
  change ProductionTree.chain (.leaf s.first)
    (((s.prefixEdges.map Prod.fst) ++ ([s.a,s.b] ++ s.suffixEdges.map Prod.fst)).zip
      (s.prefixEdges.map Prod.snd ++ ([i,s.terminal] ++ s.suffixEdges.map Prod.snd))) = _
  rw [zip_projections_append,chain_append]
  simp only [List.cons_append,List.nil_append,List.zip_cons_cons,zip_projections,
    ProductionTree.chain,List.foldl_cons,List.foldl_nil]
  rfl

theorem position_valid (s : CrossingLayout) : 2 ≤ s.position ∧ s.position < s.colors.length := by
  simp only [position,colors,List.length_append,List.length_singleton,List.length_map,
    List.length_cons,List.length_nil]
  omega

theorem old_index (s : CrossingLayout) (i : ℕ) : (s.state i).getD (s.position-2) 0 = i := by
  simp only [state,position,Nat.add_sub_cancel,List.append_assoc]
  simp

theorem terminal_index (s : CrossingLayout) (i : ℕ) : (s.state i).getD (s.position-1) 0 = s.terminal := by
  simp only [state,position,List.append_assoc]
  rw [show s.prefixEdges.length+2-1=s.prefixEdges.length+1 by omega,← List.length_map (f := Prod.snd)]
  simp

theorem replacement (s : CrossingLayout) (i j : ℕ) :
    FuseLocal.replace (s.state i) (s.position-2) j = s.state j := by
  have ht : (s.state i).take s.prefixEdges.length = s.prefixEdges.map Prod.snd := by
    simpa only [state,List.length_map,List.cons_append,List.nil_append] using
      (List.take_append_length (l₁ := s.prefixEdges.map Prod.snd)
        (l₂ := [i,s.terminal] ++ s.suffixEdges.map Prod.snd))
  have hd : (s.state i).drop (s.prefixEdges.length+1) = s.terminal::s.suffixEdges.map Prod.snd := by
    simpa only [state,List.length_map,List.drop_succ_cons,List.drop_zero] using
      (List.drop_length_add_append (l₁ := s.prefixEdges.map Prod.snd)
        (l₂ := i::s.terminal::s.suffixEdges.map Prod.snd) 1)
  change (s.state i).take s.prefixEdges.length ++ j::(s.state i).drop (s.prefixEdges.length+1) = s.state j
  rw [ht,hd]
  rfl

end CrossingLayout
end
end JonesRec.SkeinUV.Serial

namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC FusionSequence
noncomputable section
universe u
variable {K : Type*} [Field K]

namespace CrossingLayout

def nativeFamily (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (s : CrossingLayout) (i : ℕ) :
    T.Hom (FusionSequence.Spine.finish s.terminal s.suffixEdges)
      (FusionSequence.Spine.widthAfter (s.prefixTree.width+s.a+s.b) (s.suffixEdges.map Prod.fst)) :=
  (Spine.ofEdges s.terminal (s.prefixTree.width+s.a+s.b) s.suffixEdges).context T
    (T.comp (T.wrn s.b (T.wrn s.a (s.prefixTree.eval T hδ)))
      (T.treeLeft s.prefixTree.colour s.a s.b s.terminal i))

theorem nativeFamily_tree (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0)
    (s : CrossingLayout) (i : ℕ) : HEq ((s.tree i).eval T hδ) (s.nativeFamily T hδ i) := by
  have h := chain_eval T hδ hΔ (.join s.terminal (.join i s.prefixTree (.leaf s.a)) (.leaf s.b)) s.suffixEdges
  rw [FusionSequence.eval_append_leaf T hδ _ s.b s.terminal hΔ,
    FusionSequence.eval_append_leaf T hδ _ s.a i hΔ] at h
  change HEq ((s.tree i).eval T hδ)
    ((Spine.ofEdges s.terminal (s.prefixTree.width+s.a+s.b) s.suffixEdges).context T
      (T.comp (T.wrn s.b (T.comp (T.wrn s.a (s.prefixTree.eval T hδ))
        (T.Vg s.prefixTree.colour s.a i))) (T.Vg i s.b s.terminal))) at h
  rw [T.wrn_comp,T.comp_assoc] at h
  exact h


end CrossingLayout

end
end JonesRec.SkeinUV.Serial

namespace JonesRec.SkeinUV.Serial

theorem split_two {α : Type*} (xs : List α) (k : ℕ) (hk : k+1 < xs.length) :
    ∃ pre a b post, xs=pre++a::b::post ∧ pre.length=k := by
  have hlen : 2 ≤ (xs.drop k).length := by simp only [List.length_drop]; omega
  cases he : xs.drop k with
  | nil => simp [he] at hlen
  | cons a tail =>
    cases tail with
    | nil => simp [he] at hlen
    | cons b post =>
      refine ⟨xs.take k,a,b,post,?_,?_⟩
      · rw [← he,List.take_append_drop]
      · rw [List.length_take,Nat.min_eq_left (by omega)]

theorem zip_recover (cs ns : List ℕ) (h : cs.length=ns.length) :
    (cs.zip ns).map Prod.fst=cs ∧ (cs.zip ns).map Prod.snd=ns := by
  induction cs generalizing ns with
  | nil =>
    have hn : ns=[] := by simpa using h.symm
    subst ns
    exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    cases ns with
    | nil => simp at h
    | cons n ns =>
      obtain ⟨hc,hn⟩ := ih ns (by simpa using h)
      simpa using And.intro (congrArg (List.cons c) hc) (congrArg (List.cons n) hn)

/-- Every in-range non-first crossing of a length-correct tuple has the
constructed layout. This is a decoding theorem, not an input assumption. -/
theorem crossingLayout_exists (first : ℕ) (cs ns : List ℕ) (k : ℕ)
    (hlen : ns.length=cs.length) (hk : 2 ≤ k) (hbound : k < (first::cs).length) :
    ∃ s : CrossingLayout, ∃ i, s.colors=first::cs ∧ s.state i=ns ∧ s.position=k := by
  let es := cs.zip ns
  have he : es.length=cs.length := by simp [es,hlen]
  obtain ⟨pre,a,b,post,hs,hp⟩ := split_two es (k-2) (by simp only [List.length_cons] at hbound; omega)
  let s : CrossingLayout := ⟨first,pre,a.1,b.1,b.2,post⟩
  refine ⟨s,a.2,?_,?_,?_⟩
  · have hc := (zip_recover cs ns hlen.symm).1
    change es.map Prod.fst=cs at hc
    rw [hs] at hc
    simpa [s,CrossingLayout.colors,List.map_append,List.append_assoc] using congrArg (List.cons first) hc
  · have hn := (zip_recover cs ns hlen.symm).2
    change es.map Prod.snd=ns at hn
    rw [hs] at hn
    simpa [s,CrossingLayout.state,List.map_append,List.append_assoc] using hn
  · simp only [s,CrossingLayout.position,hp]
    omega

end JonesRec.SkeinUV.Serial

namespace JonesRec.SkeinUV.Serial

theorem finish_append (r : ℕ) (xs ys : List (ℕ × ℕ)) :
    FusionSequence.Spine.finish r (xs++ys) = FusionSequence.Spine.finish (FusionSequence.Spine.finish r xs) ys := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih => exact ih x.2

theorem previous_index (first : ℕ) (es : List (ℕ × ℕ)) (tail : List ℕ) :
    (if es.length=0 then first else ((es.map Prod.snd)++tail).getD (es.length-1) 0) =
      FusionSequence.Spine.finish first es := by
  induction es using List.reverseRecOn with
  | nil => rfl
  | append_singleton es e ih =>
    rw [finish_append]
    change _ = e.2
    simp only [List.length_append,List.length_singleton,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,if_false,
      Nat.add_sub_cancel,List.map_append,List.map_cons,List.map_nil,List.append_assoc]
    rw [← List.length_map (f := Prod.snd)]
    simp

namespace CrossingLayout

theorem previous_runtime (s : CrossingLayout) (i : ℕ) :
    (if 3 ≤ s.position then (s.state i).getD (s.position-3) 0 else s.first) = s.prefixTree.colour := by
  rw [prefixTree,chain_color]
  have h := previous_index s.first s.prefixEdges (i::s.terminal::s.suffixEdges.map Prod.snd)
  by_cases hp : s.prefixEdges.length=0
  · have he : s.prefixEdges=[] := by simpa using hp
    simp [state,position,he,FusionSequence.Spine.finish,JonesRec.TLC.BinaryFusionTree.colour]
  · have hpos : 3 ≤ s.position := by unfold position; omega
    rw [if_pos hpos]
    simpa only [state,position,if_neg hp,JonesRec.TLC.BinaryFusionTree.colour,show s.prefixEdges.length+2-3=s.prefixEdges.length-1 by omega] using h

end CrossingLayout
end JonesRec.SkeinUV.Serial
