import JonesRec.SkeinUV.Halving

/-! Meaning of a >> b >> 1 for one affine inequality. The thresholds are
explicit existential bounds, not a claim that every integer color preserves
the runtime's lexicographic comparisons. -/
namespace JonesRec.SkeinUV.Label

def LexNonnegative (l : Label) : Prop :=
  0 < l.a ∨ (l.a = 0 ∧ 0 < l.b) ∨ (l.a = 0 ∧ l.b = 0 ∧ 0 ≤ l.c)

/-- Lexicographic nonnegativity is valid in a sufficiently large nested
integer chamber: choose b first, then choose a depending on b. -/
theorem nonnegative_in_chamber (l : Label) (h : l.LexNonnegative) :
    ∃ B : ℤ, ∀ b ≥ B, ∃ A : ℤ, ∀ a ≥ A, 0 ≤ l.evaluate a b := by
  rcases h with ha | ⟨ha,hb⟩ | ⟨ha,hb,hc⟩
  · refine ⟨0, fun b _ => ⟨max 0 (-(l.b*b+l.c)), ?_⟩⟩
    intro a hA
    have ha0 : 0 ≤ a := (le_max_left _ _).trans hA
    have hlo : -(l.b*b+l.c) ≤ a := (le_max_right _ _).trans hA
    have hm : a ≤ l.a*a := by
      calc a = 1*a := by ring
           _ ≤ l.a*a := mul_le_mul_of_nonneg_right (by omega) ha0
    unfold evaluate
    omega
  · refine ⟨max 0 (-l.c), fun b hB => ⟨0, ?_⟩⟩
    intro a _
    have hb0 : 0 ≤ b := (le_max_left _ _).trans hB
    have hlo : -l.c ≤ b := (le_max_right _ _).trans hB
    have hm : b ≤ l.b*b := by
      calc b = 1*b := by ring
           _ ≤ l.b*b := mul_le_mul_of_nonneg_right (by omega) hb0
    simp only [evaluate, ha, zero_mul, zero_add]
    omega
  · exact ⟨0, fun b _ => ⟨0, fun a _ => by simpa [evaluate,ha,hb] using hc⟩⟩

/-- A finite evaluation has one chamber satisfying all its admitted affine
inequalities simultaneously. The a-threshold can depend on the chosen b. -/
theorem finite_nonnegative_in_chamber {ι : Type*} (s : Finset ι) (labels : ι → Label)
    (h : ∀ i ∈ s, (labels i).LexNonnegative) :
    ∃ B : ℤ, ∀ b ≥ B, ∃ A : ℤ, ∀ a ≥ A, ∀ i ∈ s, 0 ≤ (labels i).evaluate a b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun b _ => ⟨0, fun a _ i hi => by simp at hi⟩⟩
  | @insert i s hi ih =>
    obtain ⟨Bs,hBs⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨Bi,hBi⟩ := nonnegative_in_chamber (labels i) (h i (by simp))
    refine ⟨max Bs Bi, ?_⟩
    intro b hb
    obtain ⟨As,hAs⟩ := hBs b ((le_max_left _ _).trans hb)
    obtain ⟨Ai,hAi⟩ := hBi b ((le_max_right _ _).trans hb)
    refine ⟨max As Ai, ?_⟩
    intro a ha j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hAi a ((le_max_right _ _).trans ha)
    · exact hAs a ((le_max_left _ _).trans ha) j hj

end JonesRec.SkeinUV.Label
#print axioms JonesRec.SkeinUV.Label.nonnegative_in_chamber
#print axioms JonesRec.SkeinUV.Label.finite_nonnegative_in_chamber
