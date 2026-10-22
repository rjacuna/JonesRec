import JonesRec.SkeinUV.SerialComposition

/-! A symbolic emitted word, decoded by the real compiler, exercises the
whole-tuple theorem and its program composition. -/
namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC
noncomputable section
variable {K : Type*} [Field K]

def headCrossStep (a b : ℕ) (sign : Bool) : Morse.Step [a,b] (.crossing 1 sign) :=
  ⟨.crossing [] a b [] sign,rfl,rfl⟩

theorem headCross_accepted (a b : ℕ) (sign : Bool) :
    Morse.decode [a,b] (.crossing 1 sign)=some (headCrossStep a b sign) := by
  simp [Morse.decode,Morse.accept,Morse.Action.input,Morse.Action.event,headCrossStep]

def headCrossProgram (a b : ℕ) (sign : Bool) : Morse.Program [a,b] [.crossing 1 sign] [b,a] :=
  .cons (headCrossStep a b sign) (headCross_accepted a b sign) (.nil [b,a])

theorem headCross_trace (A : K) (a b z : ℕ) (sign : Bool) :
    Trace A z (headCrossProgram a b sign) (Finsupp.single [z] 1) := by
  apply Trace.cons
  · intro ns hns
    have hn : ns=[z] := by simpa using Finsupp.support_single_subset hns
    subst ns
    exact RowCase.head_crossing ⟨a,b,z,[]⟩ sign
  · exact Trace.nil _ _

theorem headCross_compiled (T : TLCat K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (a b z : ℕ) (sign : Bool) :
    Morse.frontierValue T hδ z [b,a] (run A (headCrossProgram a b sign) (Finsupp.single [z] 1)) =
      T.comp (Morse.native T A (headCrossProgram a b sign))
        (Morse.frontierValue T hδ z [a,b] (Finsupp.single [z] 1)) :=
  run_sound T D hδ A hA h4 hδA hΔ z _ _ (headCross_trace A a b z sign)

end
end JonesRec.SkeinUV.Serial
#print axioms JonesRec.SkeinUV.Serial.headCross_compiled
