import JonesRec.SkeinUV.SerialCorrectness

namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC
noncomputable section
variable {K : Type*} [Field K]

def closeStep : Morse.Step [1,1] (.cap 0) := ⟨.cap [] [],rfl,rfl⟩
def reopenStep : Morse.Step [] (.cup 0) := ⟨.cup [] [],rfl,rfl⟩

def closeReopen : Morse.Program [1,1] [.cap 0,.cup 0] [1,1] :=
  .cons closeStep (by rfl) (.cons reopenStep (by rfl) (.nil [1,1]))

theorem closeReopen_trace (A : K) :
    Trace A 0 closeReopen (Finsupp.single [0] 1) :=
  trace_of_admissible A 0 closeReopen _ (initial_admissible 1 0 (by decide))

theorem closeReopen_valid (A : K) :
    AdmissibleFrontier 0 [1,1] (run A closeReopen (Finsupp.single [0] 1)) :=
  run_preserves A 0 closeReopen _ (initial_admissible 1 0 (by decide))

example (T : TLCat K) (D : T.Dagger) (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) :
    Morse.frontierValue T hδ 0 [1,1] (run A closeReopen (Finsupp.single [0] 1)) =
      T.comp (Morse.native T A closeReopen) (Morse.frontierValue T hδ 0 [1,1] (Finsupp.single [0] 1)) :=
  run_correct T D hδ A hA h4 hδA hΔ 0 closeReopen _ (initial_admissible 1 0 (by decide))

end
end JonesRec.SkeinUV.Serial
#print axioms JonesRec.SkeinUV.Serial.closeReopen_trace
#print axioms JonesRec.SkeinUV.Serial.closeReopen_valid
