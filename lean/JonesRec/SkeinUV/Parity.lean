import JonesRec.SkeinUV.Labels
import Mathlib.Algebra.Ring.Parity

/-! The generic sign routine accepts only even affine coefficients. This is
necessary to replace the specialized sign by the constant coefficient's sign.
It does not establish admissibility or generic-chamber inequalities. -/
namespace JonesRec.SkeinUV.Label

def SignAccepted (l : Label) : Prop := Even l.a ∧ Even l.b

theorem evaluate_even_offset (l : Label) (h : l.SignAccepted) (a b : ℤ) :
    Even (l.evaluate a b - l.c) := by
  rcases h with ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
  refine ⟨r*a + s*b, ?_⟩
  simp only [evaluate, hr, hs]
  ring

/-- Sage's sign(l)=(-1)^l.c is valid at every integer specialization
when its generic parity guard succeeds. -/
theorem sign_specialize {K : Type*} [Field K] (l : Label)
    (h : l.SignAccepted) (a b : ℤ) :
    (-1 : K) ^ l.evaluate a b = (-1 : K) ^ l.c := by
  have he := evaluate_even_offset l h a b
  have hexp : l.evaluate a b = (l.evaluate a b - l.c) + l.c := by ring
  rw [hexp, zpow_add₀ (by simp), he.neg_one_zpow, one_mul]

theorem signAccepted_add (l m : Label) (hl : l.SignAccepted) (hm : m.SignAccepted) :
    (l.add m).SignAccepted := ⟨hl.1.add hm.1, hl.2.add hm.2⟩

theorem signAccepted_neg (l : Label) (h : l.SignAccepted) :
    l.neg.SignAccepted := ⟨h.1.neg, h.2.neg⟩

end JonesRec.SkeinUV.Label
#print axioms JonesRec.SkeinUV.Label.sign_specialize
