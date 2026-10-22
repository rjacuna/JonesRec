import JonesRec.SkeinUV.AffineSupport
import JonesRec.SkeinUV.AffineBoundary

namespace JonesRec.SkeinUV.Producer.Affine
open FuseLocal
noncomputable section

/-- All paths, including zero-weight paths, have a genuine affine fusion tree.
The empty boundary is the tensor unit with zero root. -/
inductive Valid : Label → List Label → List Label → Prop where
  | empty : Valid (Label.constant 0) [] []
  | cons {x z : Label} {cs ns : List Label}
      (nonnegative : x.LexNonnegative) (chain : Chain x cs ns z) : Valid z (x::cs) ns

namespace Valid

theorem restore {a c i z : Label} {cs ns : List Label}
    (ha : a.LexNonnegative) (hadm : admissible a c i=true)
    (h : Valid z (i::cs) ns) : Valid z (a::c::cs) (i::ns) := by
  cases h with
  | cons _ ht => exact .cons ha (.cons hadm ht)

end Valid

/-- Destination enumeration is independent of the coefficient field. -/
def destinations (colors state : List Label) : Morse.Event → List (List Label)
  | .crossing k _ =>
    if k=1 then [state] else
      let x := if 3≤k then state.getD (k-3) geometry.zero else colors.headD geometry.zero
      (geometry.candidates x (colors.getD k geometry.zero)
        (colors.getD (k-1) geometry.zero) (state.getD (k-1) geometry.zero)).map
        (replace state (k-2))
  | .cup p =>
    if p=0 then
      if colors=[] then [[geometry.zero]] else [geometry.zero::colors.headD geometry.zero::state]
    else
      let x := if 1<p then state.getD (p-2) geometry.zero else colors.headD geometry.zero
      (geometry.candidates x geometry.one x geometry.one).map fun i =>
        state.take (p-1)++i::x::state.drop (p-1)
  | .cap p =>
    if p=0 then
      if state.getD 0 geometry.zero=geometry.zero then [state.drop 2] else []
    else
      let x := if 1<p then state.getD (p-2) geometry.zero else colors.headD geometry.zero
      if state.getD p geometry.zero=x then [state.take (p-1)++state.drop (p+1)] else []
  | .block _ _ => []

theorem serialRows_destinations {K : Type*} [CommRing K] (s : Scalars Label K)
    (colors state : List Label) (e : Morse.Event) :
    (Producer.serialRows geometry s colors state e).map Prod.fst=destinations colors state e := by
  cases e <;> simp only [Producer.serialRows,destinations]
  all_goals (try split_ifs) <;> simp [List.map_map,Function.comp_def]

private theorem cup_deeper (a c i : Label) (cs ns : List Label) (p : ℕ) :
    destinations (a::c::cs) (i::ns) (.cup (p+2))=
      (destinations (i::cs) ns (.cup (p+1))).map (List.cons i) := by
  cases p <;> simp [destinations,geometry,List.map_map,Function.comp_def,Nat.add_assoc]

private theorem cap_deeper (a c i : Label) (cs ns : List Label) (p : ℕ) :
    destinations (a::c::cs) (i::ns) (.cap (p+2))=
      (destinations (i::cs) ns (.cap (p+1))).map (List.cons i) := by
  cases p <;> simp [destinations,geometry,Nat.add_assoc]
  all_goals split_ifs <;> simp

private theorem crossing_deeper (a c i : Label) (cs ns : List Label) (k : ℕ) (sign : Bool) :
    destinations (a::c::cs) (i::ns) (.crossing (k+3) sign)=
      (destinations (i::cs) ns (.crossing (k+2) sign)).map (List.cons i) := by
  cases k <;> simp [destinations,geometry,replace,List.map_map,Function.comp_def,Nat.add_assoc]

private theorem cup_colors_deeper (a c i : Label) (cs : List Label) (p : ℕ) :
    Producer.nextColors geometry (a::c::cs) (.cup (p+2))=
      a::c::(Producer.nextColors geometry (i::cs) (.cup (p+1))).tail := by
  simp [Producer.nextColors,geometry,Nat.add_assoc]

private theorem cap_colors_deeper (a c i : Label) (cs : List Label) (p : ℕ) :
    Producer.nextColors geometry (a::c::cs) (.cap (p+2))=
      a::c::(Producer.nextColors geometry (i::cs) (.cap (p+1))).tail := by
  simp [Producer.nextColors,geometry,Nat.add_assoc]

private theorem crossing_colors_deeper (a c i : Label) (cs : List Label) (k : ℕ) (sign : Bool) :
    Producer.nextColors geometry (a::c::cs) (.crossing (k+3) sign)=
      a::c::(Producer.nextColors geometry (i::cs) (.crossing (k+2) sign)).tail := by
  simp [Producer.nextColors,geometry,Nat.add_assoc]

private theorem cup_head (i : Label) (cs : List Label) (p : ℕ) :
    (Producer.nextColors geometry (i::cs) (.cup (p+1))).head?=some i := by
  simp [Producer.nextColors]

private theorem cap_head (i : Label) (cs : List Label) (p : ℕ) :
    (Producer.nextColors geometry (i::cs) (.cap (p+1))).head?=some i := by
  simp [Producer.nextColors]

private theorem crossing_head (i : Label) (cs : List Label) (k : ℕ) (sign : Bool) :
    (Producer.nextColors geometry (i::cs) (.crossing (k+2) sign)).head?=some i := by
  simp [Producer.nextColors]

private theorem cons_tail_of_head {x : Label} {xs : List Label} (h : xs.head?=some x) :
    xs=x::xs.tail := by cases xs <;> simp_all

theorem cup_preserves (p : ℕ) {colors state : List Label} {root : Label}
    (valid : Valid root colors state) (bound : p≤colors.length)
    {dest : List Label} (member : dest∈destinations colors state (.cup p)) :
    Valid root (Producer.nextColors geometry colors (.cup p)) dest := by
  induction p using Nat.strong_induction_on generalizing colors state dest with
  | h p ih =>
    cases p with
    | zero =>
      cases valid with
      | empty =>
        simp [destinations,geometry] at member
        subst dest
        exact .cons (by first | decide | norm_num [geometry,Label.LexNonnegative,Label.constant]) (.cons (by first | decide | norm_num [geometry,Label.LexNonnegative,Label.constant]) (.nil _))
      | @cons x z cs ns hx chain =>
        simp [destinations,geometry] at member
        subst dest
        exact .cons (by first | decide | norm_num [geometry,Label.LexNonnegative,Label.constant]) (.cons (by first | decide | norm_num [geometry,Label.LexNonnegative,Label.constant])
          (.cons (admissible_zero_left x hx) chain))
    | succ p =>
      cases p with
      | zero =>
        cases valid with
        | empty => simp at bound
        | @cons x z cs ns hx chain =>
          simp only [destinations,show (1:ℕ)≠0 by decide,if_false,
            show ¬(1:ℕ)<1 by decide,geometry,List.headD_cons,Nat.sub_self,
            List.take_zero,List.drop_zero,List.nil_append] at member
          obtain ⟨i,hi,rfl⟩ := List.mem_map.mp member
          have ha := (candidate_admissible x (Label.constant 1) x (Label.constant 1) i hi).1
          simpa [Producer.nextColors,geometry] using
            (Valid.cons hx (.cons ha (.cons (admissible_rotate _ _ _
              (by simpa [admissible_comm] using ha)) chain)))
      | succ p =>
        cases valid with
        | empty => simp at bound
        | @cons a z cs ns ha chain =>
          cases chain with
          | nil => simp at bound
          | @cons _ c i _ cs ns hac rest =>
            rw [cup_deeper] at member
            obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp member
            have hv : Valid _ (i::cs) ns := .cons (admissible_nonnegative _ _ _ hac).2.2 rest
            have hrec := ih (p+1) (by omega) hv (by simpa using Nat.le_of_succ_le_succ bound) ht
            have he := cons_tail_of_head (cup_head i cs p)
            rw [he] at hrec
            rw [cup_colors_deeper]
            exact Valid.restore ha hac hrec

theorem cap_preserves (p : ℕ) {colors state : List Label} {root : Label}
    (valid : Valid root colors state) (bound : p+1<colors.length)
    {dest : List Label} (member : dest∈destinations colors state (.cap p)) :
    Valid root (Producer.nextColors geometry colors (.cap p)) dest := by
  induction p using Nat.strong_induction_on generalizing colors state dest with
  | h p ih =>
    cases p with
    | zero =>
      cases valid with
      | empty => simp at bound
      | @cons a z cs ns ha chain =>
        cases chain with
        | nil => simp at bound
        | @cons _ c i _ cs ns hac rest =>
          by_cases hi : i=Label.constant 0
          · subst i
            simp [destinations,geometry] at member
            subst dest
            cases rest with
            | nil => exact .empty
            | @cons _ d j _ cs ns hd tail =>
              have he := admissible_zero_cancel d j hd
              subst j
              exact .cons (admissible_nonnegative _ _ _ hd).2.1 tail
          · simp [destinations,geometry,hi] at member
    | succ p =>
      cases p with
      | zero =>
        cases valid with
        | empty => simp at bound
        | @cons a z cs ns ha chain =>
          cases chain with
          | nil => simp at bound
          | @cons _ c i _ cs ns hac rest =>
            cases rest with
            | nil => simp at bound
            | @cons _ d j _ cs ns hd tail =>
              by_cases hj : j=a
              · subst j
                simp [destinations,geometry] at member
                subst dest
                exact .cons ha tail
              · simp [destinations,geometry,hj] at member
      | succ p =>
        cases valid with
        | empty => simp at bound
        | @cons a z cs ns ha chain =>
          cases chain with
          | nil => simp at bound
          | @cons _ c i _ cs ns hac rest =>
            rw [cap_deeper] at member
            obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp member
            have hv : Valid _ (i::cs) ns := .cons (admissible_nonnegative _ _ _ hac).2.2 rest
            have hrec := ih (p+1) (by omega) hv (by simp only [List.length_cons] at bound ⊢; omega) ht
            have he := cons_tail_of_head (cap_head i cs p)
            rw [he] at hrec
            rw [cap_colors_deeper]
            exact Valid.restore ha hac hrec

theorem crossing_preserves (k : ℕ) (sign : Bool) {colors state : List Label} {root : Label}
    (valid : Valid root colors state) (bound : 1≤k ∧ k<colors.length)
    {dest : List Label} (member : dest∈destinations colors state (.crossing k sign)) :
    Valid root (Producer.nextColors geometry colors (.crossing k sign)) dest := by
  induction k using Nat.strong_induction_on generalizing colors state dest with
  | h k ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        cases valid with
        | empty => simp at bound
        | @cons a z cs ns ha chain =>
          cases chain with
          | nil => simp at bound
          | @cons _ c i _ cs ns hac rest =>
            simp [destinations] at member
            subst dest
            simpa [Producer.nextColors,geometry] using
              (Valid.cons (admissible_nonnegative _ _ _ hac).2.1
                (.cons (by simpa only [admissible_comm] using hac) rest))
      | succ k =>
        cases k with
        | zero =>
          cases valid with
          | empty => simp at bound
          | @cons a z cs ns ha chain =>
            cases chain with
            | nil => simp at bound
            | @cons _ c i _ cs ns hac rest =>
              cases rest with
              | nil => simp at bound
              | @cons _ d j _ cs ns hd tail =>
                simp [destinations,geometry,replace] at member
                obtain ⟨e,he,rfl⟩ := member
                obtain ⟨hae,hce⟩ := candidate_admissible a d c j e he
                simpa [Producer.nextColors,geometry] using
                  (Valid.cons ha (.cons hae (.cons (admissible_rotate _ _ _ hce) tail)))
        | succ k =>
          cases valid with
          | empty => simp at bound
          | @cons a z cs ns ha chain =>
            cases chain with
            | nil => simp at bound
            | @cons _ c i _ cs ns hac rest =>
              rw [crossing_deeper] at member
              obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp member
              have hv : Valid _ (i::cs) ns := .cons (admissible_nonnegative _ _ _ hac).2.2 rest
              have hrec := ih (k+2) (by omega) hv (by
                simp only [List.length_cons] at bound ⊢
                omega) ht
              have he := cons_tail_of_head (crossing_head i cs k sign)
              rw [he] at hrec
              rw [crossing_colors_deeper]
              exact Valid.restore ha hac hrec

def eventAllowed (colors : List Label) : Morse.Event → Bool
  | .crossing k _ => decide (1≤k ∧ k<colors.length)
  | .cup p => decide (p≤colors.length)
  | .cap p => decide (p+1<colors.length ∧
      colors.getD p geometry.zero=colors.getD (p+1) geometry.zero)
  | .block _ _ => false

theorem row_preserves {K : Type*} [CommRing K] (s : Scalars Label K)
    {colors state : List Label} {root : Label} (e : Morse.Event)
    (valid : Valid root colors state) (allowed : eventAllowed colors e=true)
    {dest : List Label} {co : K} (member : (dest,co)∈Producer.serialRows geometry s colors state e) :
    Valid root (Producer.nextColors geometry colors e) dest := by
  have hm : dest∈destinations colors state e := by
    rw [← serialRows_destinations s]
    exact List.mem_map.mpr ⟨(dest,co),member,rfl⟩
  cases e with
  | crossing k sign => exact crossing_preserves k sign valid (of_decide_eq_true allowed) hm
  | cup p => exact cup_preserves p valid (of_decide_eq_true allowed) hm
  | cap p => exact cap_preserves p valid (of_decide_eq_true allowed).1 hm
  | block p n => simp [eventAllowed] at allowed

/-- Simultaneous boundary and support preservation for the complete source
serial interpreter. No intermediate trace or frontier is supplied. -/
theorem serial_preserves {K : Type*} [CommRing K] (s : Scalars Label K)
    (events : List Morse.Event) {colors finish : List Label} {root : Label}
    (accepted : boundary colors events=some finish) (paths : Paths Label K)
    (valid : ∀ row∈paths, Valid root colors row.1) :
    (Producer.serial geometry s colors events paths).1=finish ∧
      ∀ row∈(Producer.serial geometry s colors events paths).2, Valid root finish row.1 := by
  induction events generalizing colors paths with
  | nil =>
    simp only [boundary,Option.some.injEq] at accepted
    subst finish
    exact ⟨rfl,valid⟩
  | cons e es ih =>
    change (if eventAllowed colors e then boundary (Producer.nextColors geometry colors e) es
      else none)=some finish at accepted
    by_cases ha : eventAllowed colors e=true
    · rw [if_pos ha] at accepted
      apply ih accepted
      intro row hr
      obtain ⟨old,ho,dest,hd,he⟩ := (by
        simpa only [Producer.expand,List.mem_flatMap,List.mem_map] using hr)
      cases he
      exact row_preserves s e (valid old ho) ha hd
    · simp [ha] at accepted

theorem Chain.nonnegative {x z : Label} {cs ns : List Label} (h : Chain x cs ns z)
    (hx : x.LexNonnegative) :
    (∀ l∈x::cs, l.LexNonnegative) ∧ (∀ l∈ns, l.LexNonnegative) := by
  induction h with
  | nil x => simp [hx]
  | @cons x c i z cs ns hadm tail ih =>
    obtain ⟨_,hc,hi⟩ := admissible_nonnegative x c i hadm
    obtain ⟨hcs,hns⟩ := ih hi
    constructor
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hx
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hc
      exact hcs l (List.mem_cons_of_mem i hl)
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hi
      exact hns l hl

theorem Valid.nonnegative {root : Label} {colors state : List Label}
    (h : Valid root colors state) : ∀ l∈colors++state, l.LexNonnegative := by
  cases h with
  | empty => simp
  | cons hx chain =>
    obtain ⟨hc,hs⟩ := chain.nonnegative hx
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · exact hc l hl
    · exact hs l hl

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.cup_preserves

#print axioms JonesRec.SkeinUV.Producer.Affine.serial_preserves
