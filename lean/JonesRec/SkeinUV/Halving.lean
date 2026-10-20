import JonesRec.SkeinUV.Parity
import Lean.Elab.Tactic.Omega

/-! Exact division by two at the label boundary. The runtime rejects a label
unless every coefficient is divisible by two; no rounded specialization is
substituted for that guard. Generic ordering is not used in these lemmas. -/
namespace JonesRec.SkeinUV.Label

def AllEven (l : Label) : Prop := Even l.a ∧ Even l.b ∧ Even l.c
def half (l : Label) : Label := ⟨l.a / 2, l.b / 2, l.c / 2⟩

theorem exists_double (l : Label) (h : l.AllEven) : ∃ m : Label, l = m.add m := by
  rcases l with ⟨la, lb, lc⟩
  rcases h with ⟨⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩⟩
  exact ⟨⟨r,s,t⟩, by simp only [add]; congr 1⟩

@[simp] theorem half_double (l : Label) : (l.add l).half = l := by
  rcases l with ⟨la,lb,lc⟩
  simp only [half, add]
  congr 1 <;> omega

theorem half_evaluate (l : Label) (h : l.AllEven) (a b : ℤ) :
    l.half.evaluate a b = l.evaluate a b / 2 := by
  obtain ⟨m,rfl⟩ := exists_double l h
  rw [half_double, evaluate_add]
  omega

theorem allEven_evaluate (l : Label) (h : l.AllEven) (a b : ℤ) :
    Even (l.evaluate a b) := by
  obtain ⟨m,rfl⟩ := exists_double l h
  exact ⟨m.evaluate a b, evaluate_add m m a b⟩

end JonesRec.SkeinUV.Label
#print axioms JonesRec.SkeinUV.Label.half_evaluate
#print axioms JonesRec.SkeinUV.Label.allEven_evaluate
