import JonesRec.SkeinUV.SerialInsertionCompiler

/-! Concrete row proofs for the native primitives constructed by the compiler. -/
namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC
noncomputable section
universe u
variable {K : Type*} [Field K]

namespace CrossingLayout

def action (s : CrossingLayout) (sign : Bool) : Morse.Action :=
  .crossing (s.first::s.prefixEdges.map Prod.fst) s.a s.b (s.suffixEdges.map Prod.fst) sign

theorem action_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (s : CrossingLayout) (i : ℕ) (sign : Bool)
    (hi : TLCat.Adm s.prefixTree.colour s.a i ∧ TLCat.Adm i s.b s.terminal) :
    Frontier.denote (Morse.basis T hδ s.root (s.action sign).output)
      (kernel A (s.action sign).input (s.action sign).event (s.state i)) =
    T.comp ((s.action sign).code.eval T A)
      (Morse.basis T hδ s.root (s.action sign).input (s.state i)) := by
  convert s.runtime_rows_sound T D hδ A hA h4 hδA hΔ i sign hi using 1 <;>
    simp [action,Morse.Action.input,Morse.Action.output,Morse.Action.event,Morse.Action.code,
    Morse.Code.eval,colors,swapped,position,s.prefix_width,List.sum_append,List.sum_cons,
    List.append_assoc,List.cons_append,List.nil_append,Nat.add_assoc,List.length_cons,List.length_map,T.comp_assoc] <;> rfl

end CrossingLayout
namespace InsertionLayout

def cupAction (s : InsertionLayout) : Morse.Action :=
  .cup (s.first::s.prefixEdges.map Prod.fst) (s.suffixEdges.map Prod.fst)
def capAction (s : InsertionLayout) : Morse.Action :=
  .cap (s.first::s.prefixEdges.map Prod.fst) (s.suffixEdges.map Prod.fst)

theorem cup_action_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (s : InsertionLayout) :
    Frontier.denote (Morse.basis T hδ s.root s.cupAction.output)
      (kernel A s.cupAction.input s.cupAction.event s.sourceState) =
    T.comp (s.cupAction.code.eval T A)
      (Morse.basis T hδ s.root s.cupAction.input s.sourceState) := by
  convert s.runtime_cup_sound T D hδ A hA h4 hδA hΔ using 1 <;>
    simp [cupAction,Morse.Action.input,Morse.Action.output,Morse.Action.event,Morse.Action.code,
    Morse.Code.eval,sourceColors,targetColors,position,s.prefix_width,List.sum_append,List.sum_cons,
    List.append_assoc,List.cons_append,List.nil_append,Nat.add_assoc,List.length_cons,List.length_map,T.comp_assoc] <;> rfl

theorem cap_action_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (s : InsertionLayout) (i : ℕ)
    (hi : TLCat.Adm s.prefixTree.colour 1 i ∧ TLCat.Adm i 1 s.prefixTree.colour) :
    Frontier.denote (Morse.basis T hδ s.root s.capAction.output)
      (kernel A s.capAction.input s.capAction.event (s.targetState i)) =
    T.comp (s.capAction.code.eval T A)
      (Morse.basis T hδ s.root s.capAction.input (s.targetState i)) := by
  convert s.runtime_cap_sound T D hδ A hA h4 hδA hΔ i hi using 1 <;>
    simp [capAction,Morse.Action.input,Morse.Action.output,Morse.Action.event,Morse.Action.code,
    Morse.Code.eval,sourceColors,targetColors,position,s.prefix_width,List.sum_append,List.sum_cons,
    List.append_assoc,List.cons_append,List.nil_append,Nat.add_assoc,List.length_cons,List.length_map,T.comp_assoc] <;> rfl

end InsertionLayout
end
end JonesRec.SkeinUV.Serial
#print axioms JonesRec.SkeinUV.Serial.CrossingLayout.action_sound
#print axioms JonesRec.SkeinUV.Serial.InsertionLayout.cup_action_sound
#print axioms JonesRec.SkeinUV.Serial.InsertionLayout.cap_action_sound
