import JonesRec.SkeinUV.AffinePrimitiveTransport
import JonesRec.SkeinUV.AffineSerialSupport

namespace JonesRec.SkeinUV.Producer.Affine
noncomputable section

def ExpressionSupported : Syntax.Expr Label → Prop
  | .constant _ => True
  | .atom q => QuerySupported q
  | .add x y => ExpressionSupported x ∧ ExpressionSupported y
  | .mul x y => ExpressionSupported x ∧ ExpressionSupported y
  | .pow x _ => ExpressionSupported x

theorem supported_sum (xs : List (Syntax.Expr Label))
    (h : ∀ e∈xs, ExpressionSupported e) : ExpressionSupported (Syntax.sum xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨h x (by simp),ih (fun y hy => h y (by simp [hy]))⟩

private theorem cup_deeper (a c i : Label) (cs ns : List Label) (p : ℕ) :
    Syntax.serialRows geometry (Syntax.scalars Label) (a::c::cs) (i::ns) (.cup (p+2))=
      (Syntax.serialRows geometry (Syntax.scalars Label) (i::cs) ns (.cup (p+1))).map
        (fun row => (i::row.1,row.2)) := by
  cases p <;> simp [Syntax.serialRows,List.map_map,Function.comp_def,Nat.add_assoc]
private theorem cap_deeper (a c i : Label) (cs ns : List Label) (p : ℕ) :
    Syntax.serialRows geometry (Syntax.scalars Label) (a::c::cs) (i::ns) (.cap (p+2))=
      (Syntax.serialRows geometry (Syntax.scalars Label) (i::cs) ns (.cap (p+1))).map
        (fun row => (i::row.1,row.2)) := by
  cases p <;> simp [Syntax.serialRows,Nat.add_assoc]
  all_goals split_ifs <;> simp
private theorem crossing_deeper (a c i : Label) (cs ns : List Label) (k : ℕ) (sign : Bool) :
    Syntax.serialRows geometry (Syntax.scalars Label) (a::c::cs) (i::ns) (.crossing (k+3) sign)=
      (Syntax.serialRows geometry (Syntax.scalars Label) (i::cs) ns (.crossing (k+2) sign)).map
        (fun row => (i::row.1,row.2)) := by
  cases k <;> simp [Syntax.serialRows,FuseLocal.replace,List.map_map,Function.comp_def,Nat.add_assoc]

private theorem adm_zero (a : Label) (ha : a.LexNonnegative) :
    admissible a a geometry.zero=true := by
  exact admissible_rotate _ _ _ (admissible_rotate _ _ _ (admissible_zero_left a ha))

private theorem cup_query_support (p : ℕ) {colors state : List Label} {root : Label}
    (valid : Valid root colors state) (bound : p≤colors.length)
    (row : List Label × Syntax.Expr Label)
    (member : row∈Syntax.serialRows geometry (Syntax.scalars Label) colors state (.cup p)) :
    ExpressionSupported row.2 := by
  induction p using Nat.strong_induction_on generalizing colors state row with
  | h p ih =>
    cases p with
    | zero =>
      cases valid with
      | empty => simp [Syntax.serialRows] at member; subst row; trivial
      | cons _ _ => simp [Syntax.serialRows] at member; subst row; trivial
    | succ p =>
      cases p with
      | zero =>
        cases valid with
        | empty => simp at bound
        | @cons x z cs ns hx chain =>
          simp only [Syntax.serialRows,show (1:ℕ)≠0 by decide,if_false,
            show ¬(1:ℕ)<1 by decide,List.headD_cons,Nat.sub_self,
            List.take_zero,List.drop_zero,List.nil_append] at member
          obtain ⟨i,hi,rfl⟩ := List.mem_map.mp member
          have hadm := (candidate_admissible x geometry.one x geometry.one i hi).1
          change admissible geometry.one geometry.one geometry.zero=true ∧
            admissible x x geometry.zero=true ∧ admissible geometry.one x i=true ∧ admissible geometry.one x i=true
          exact ⟨by decide,adm_zero x hx,by simpa [admissible_comm] using hadm,
            by simpa [admissible_comm] using hadm⟩
      | succ p =>
        cases valid with
        | empty => simp at bound
        | @cons a z cs ns ha chain =>
          cases chain with
          | nil => simp at bound
          | @cons _ c i _ cs ns hac rest =>
            rw [cup_deeper] at member
            obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp member
            exact ih (p+1) (by omega) (.cons (admissible_nonnegative _ _ _ hac).2.2 rest)
              (by simpa using Nat.le_of_succ_le_succ bound) tail ht

private theorem crossing_query_support (k : ℕ) (sign : Bool) {colors state : List Label} {root : Label}
    (valid : Valid root colors state) (bound : 1≤k ∧ k<colors.length)
    (row : List Label × Syntax.Expr Label)
    (member : row∈Syntax.serialRows geometry (Syntax.scalars Label) colors state (.crossing k sign)) :
    ExpressionSupported row.2 := by
  induction k using Nat.strong_induction_on generalizing colors state row with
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
          | @cons _ b i _ cs ns hab rest =>
            simp [Syntax.serialRows] at member
            subst row
            exact hab
      | succ k =>
        cases k with
        | zero =>
          cases valid with
          | empty => simp at bound
          | @cons a z cs ns ha chain =>
            cases chain with
            | nil => simp at bound
            | @cons _ b i _ cs ns hab rest =>
              cases rest with
              | nil => simp at bound
              | @cons _ c j _ cs ns hij tail =>
                simp only [Syntax.serialRows,show (2:ℕ)≠1 by decide,if_false,
                  show ¬(3:ℕ)≤2 by decide,List.headD_cons,
                  List.getD_cons_zero,List.getD_cons_succ,Nat.reduceSub] at member
                obtain ⟨dest,hd,rfl⟩ := List.mem_map.mp member
                obtain ⟨had,hbd⟩ := candidate_admissible a c b j dest hd
                apply supported_sum
                intro expression hexpression
                obtain ⟨e,he,rfl⟩ := List.mem_map.mp hexpression
                obtain ⟨hbc,haj⟩ := candidate_admissible b c a j e he
                change (QuerySupported (.recouple a b i c j e) ∧ QuerySupported (.twist b c e sign)) ∧
                  QuerySupported (.recouple c b e j a dest)
                exact ⟨⟨⟨hab,admissible_rotate _ _ _ (admissible_rotate _ _ _ hij),haj,hbc⟩,hbc⟩,
                  ⟨by simpa [admissible_comm] using hbc,by simpa [admissible_comm] using haj,
                    by simpa [admissible_comm] using had,hbd⟩⟩
        | succ k =>
          cases valid with
          | empty => simp at bound
          | @cons a z cs ns ha chain =>
            cases chain with
            | nil => simp at bound
            | @cons _ c i _ cs ns hac rest =>
              rw [crossing_deeper] at member
              obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp member
              exact ih (k+2) (by omega) (.cons (admissible_nonnegative _ _ _ hac).2.2 rest)
                (by simp only [List.length_cons] at bound ⊢; omega) tail ht

private theorem cap_query_support (p : ℕ) {colors state : List Label} {root : Label}
    (valid : Valid root colors state)
    (bound : p+1<colors.length ∧ colors.getD p geometry.zero=colors.getD (p+1) geometry.zero)
    (row : List Label × Syntax.Expr Label)
    (member : row∈Syntax.serialRows geometry (Syntax.scalars Label) colors state (.cap p)) :
    ExpressionSupported row.2 := by
  induction p using Nat.strong_induction_on generalizing colors state row with
  | h p ih =>
    cases p with
    | zero =>
      cases valid with
      | empty => simp at bound
      | @cons a z cs ns ha chain =>
        simp only [Syntax.serialRows,ite_true,List.getD_cons_zero] at member
        split at member
        · simp only [List.mem_singleton] at member
          subst row
          exact ha
        · contradiction
    | succ p =>
      cases p with
      | zero =>
        cases valid with
        | empty => simp at bound
        | @cons a z cs ns ha chain =>
          cases chain with
          | nil => simp at bound
          | @cons _ b i _ cs ns hab rest =>
            cases rest with
            | nil => simp at bound
            | @cons _ c j _ cs ns hij tail =>
              have hbc : b=c := by simpa using bound.2
              subst c
              simp only [Syntax.serialRows,show (1:ℕ)≠0 by decide,if_false,
                show ¬(1:ℕ)<1 by decide,List.headD_cons,List.getD_cons_zero,
                List.getD_cons_succ,Nat.reduceSub] at member
              split at member
              · rename_i hja
                simp only [List.mem_singleton] at member
                subst row
                have hb := (admissible_nonnegative _ _ _ hab).2.1
                change QuerySupported (.recouple a b i b a geometry.zero) ∧ QuerySupported (.delta b)
                exact ⟨⟨hab,by simpa [hja,admissible_comm] using hab,adm_zero a ha,adm_zero b hb⟩,hb⟩
              · contradiction
      | succ p =>
        cases valid with
        | empty => simp at bound
        | @cons a z cs ns ha chain =>
          cases chain with
          | nil => simp at bound
          | @cons _ c i _ cs ns hac rest =>
            rw [cap_deeper] at member
            obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp member
            exact ih (p+1) (by omega) (.cons (admissible_nonnegative _ _ _ hac).2.2 rest)
              (by constructor
                  · simp only [List.length_cons] at bound ⊢; omega
                  · simpa only [List.getD_cons_succ] using bound.2) tail ht

/-- Every scalar occurrence of every accepted serial event has the required
support, derived from its actual affine tree and boundary checks. -/
theorem serial_row_query_support (event : Morse.Event) {colors state : List Label} {root : Label}
    (valid : Valid root colors state) (allowed : eventAllowed colors event=true)
    (row : List Label × Syntax.Expr Label)
    (member : row∈Syntax.serialRows geometry (Syntax.scalars Label) colors state event) :
    ExpressionSupported row.2 := by
  cases event with
  | cup p => exact cup_query_support p valid (of_decide_eq_true allowed) row member
  | cap p => exact cap_query_support p valid (of_decide_eq_true allowed) row member
  | crossing k sign => exact crossing_query_support k sign valid (of_decide_eq_true allowed) row member
  | block _ _ => simp [eventAllowed] at allowed

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.serial_row_query_support
