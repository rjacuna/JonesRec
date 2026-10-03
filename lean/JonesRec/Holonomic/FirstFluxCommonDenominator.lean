import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-! Small rational assembly lemmas. Coefficient identities and denominator
nonvanishing are separate obligations; no sequence vanishing is assumed. -/
namespace JonesRec.Holonomic.FirstFluxCommonDenominator
open scoped BigOperators
variable {K : Type*} [Field K]

theorem fraction (a b c D : K) (hb : b ≠ 0) (hD : D ≠ 0)
    (hbc : b*c=D) : a/b=(a*c)/D := by
  apply (div_eq_div_iff hb hD).mpr
  rw [← hbc]
  ring

theorem finite_sum {ι : Type*} [Fintype ι] (a b c : ι → K) (D : K)
    (hb : ∀ i, b i ≠ 0) (hD : D ≠ 0) (hbc : ∀ i, b i*c i=D) :
    (∑ i, a i/b i)=(∑ i, a i*c i)/D := by
  have hf (i : ι) : a i/b i=(a i*c i)/D := fraction _ _ _ _ (hb i) hD (hbc i)
  simp_rw [hf]
  rw [Finset.sum_div]

#print axioms fraction
#print axioms finite_sum
end JonesRec.Holonomic.FirstFluxCommonDenominator
