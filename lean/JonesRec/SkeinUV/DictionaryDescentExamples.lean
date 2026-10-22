import JonesRec.SkeinUV.ProductionDescent

namespace JonesRec.SkeinUV.CharacterDescent.DictionaryExamples
open WeylDictionary LaurentDictionary CharacterDictionary ProductionDescent
noncomputable section

/-- The origin is a singleton, even under two independent sign reflections. -/
example : orbit (0,0,0)={(0,0,0)} := by ext k; simp [orbit,signs]
example : orbit (0,2,0)={(0,2,0),(0,-2,0)} := by ext k; simp [orbit,signs]
example : (orbit (0,2,3)).card=4 := by
  unfold orbit
  rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),Finset.card_product]
  norm_num [signs]

/-- Negative shifted exponents use exact integer division and the compensating
A shift; the resulting map has an explicit inverse on the accepted lattice. -/
example : transport (1,3,2) (-4,-3,-6)= (5,-3,-2) := by decide
example : restore (1,3,2) (5,-3,-2)=(-4,-3,-6) := by decide

/-- A missing reflected term is a real invariance failure. -/
theorem missing_reflection : ¬ accepts (Finsupp.single (0,1,0) (1:ℚ)) := by
  intro h
  have hi := (accepts_iff _).mp h (0,-1,0)
  norm_num [canonical,representative] at hi

def origin : Key := (0,0,0)
def constantNumerator : Key →₀ ℚ := Finsupp.single origin 3
def unitDenominator : Key →₀ ℚ := Finsupp.single origin 1

theorem constant_accepts : (run constantNumerator unitDenominator).isSome=true := by
  have hs : (1 : Polynomial ℚ).support={0} := by
    simpa using (Polynomial.support_C (show (1:ℚ)≠0 by norm_num))
  have hd : (readDenominator unitDenominator).isSome=true := by
    rw [readDenominator_isSome]
    norm_num [unitDenominator]
  cases he : readDenominator unitDenominator with
  | none => simp [he] at hd
  | some d =>
    have hk : d.key=origin := d.key_of_single origin 1 (by norm_num)
    have hc : d.coefficient=1 := d.coefficient_of_single origin 1 (by norm_num)
    apply (run_isSome _ _).mpr
    refine ⟨d,he,?_,?_,?_⟩
    · simp [supportedLattice,constantNumerator,hk,lattice,origin]
    · simp [accepts,keys,groups,constantNumerator,hk,hc,transport,origin,orbit,signs,representative]
    · simp [integral,expand,keys,groups,constantNumerator,hk,hc,transport,origin,
        orbitPolynomial,representative,canonical,hs,Polynomial.coeff_one]

theorem rejects_zero_denominator : output constantNumerator 0=none := by
  apply rejects_nonmonomial
  simp

/-- Integrality is checked on accumulated output, not on raw summands. -/
example : integral (Finsupp.single (0,0,0) (1/2:ℚ)+Finsupp.single (0,0,0) (1/2:ℚ)) := by
  norm_num [← Finsupp.single_add,integral]

example : ¬ integral (Finsupp.single (0,0,0) (1/2:ℚ)) := by
  simp [integral]

end
end JonesRec.SkeinUV.CharacterDescent.DictionaryExamples
#print axioms JonesRec.SkeinUV.CharacterDescent.DictionaryExamples.constant_accepts
#print axioms JonesRec.SkeinUV.CharacterDescent.DictionaryExamples.missing_reflection
#print axioms JonesRec.SkeinUV.CharacterDescent.DictionaryExamples.rejects_zero_denominator
