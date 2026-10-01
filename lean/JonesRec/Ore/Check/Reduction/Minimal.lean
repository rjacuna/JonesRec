import JonesRec.Ore.Check.Reduction.Planted
import JonesRec.Ore.Ann

/-! A full planted reduction: (E-2)(E-q) -> E-q, with minimality.
Only the input recurrence and F(0)=1, F(1)=q are hypotheses. -/
namespace ReductionPlanted
open JonesRec.Ore JonesRec.Ore.PolyAction

theorem B_exactOrd : ExactOrd (toOre q B) 1 := by
  constructor
  · intro i hi
    simp [toOre, B, SkewPolynomial.coeff_monomial, SkewPolynomial.coeff_C,
      show ¬ (i = 0) by omega, show ¬ (1 = i) by omega]
  · simp [toOre, B, SkewPolynomial.coeff_monomial]

theorem minimal (f : ℕ → RatFunc ℚ)
    (hP : ∀ N, 0 ≤ N → PolyAction.act q P f N = 0)
    (hvalues : ∀ N ∈ ({0, 1} : Finset ℕ), f N = values N) :
    ann (f : Gm (RatFunc ℚ)) = Submodule.span (QWeyl (RatFunc ℚ) q) {toOre q B} := by
  have hf : (f : Gm (RatFunc ℚ)) ≠ 0 := by
    refine germ_ne_zero_of_window f 2 0 (coefficient q P) ?_ ?_ 0 (by omega) ?_
    · intro N hN
      rw [← act_eq_sum q P 2 (by simp [P])]
      exact hP N hN
    · intro N _
      simp [coefficient, P, q, RatFunc.X_ne_zero]
    · rw [hvalues 0 (by decide)]
      norm_num [values]
  exact ann_eq_span (toOre q B) 1 B_exactOrd (annihilates f hP hvalues)
    (fun R hR hRf => eq_zero_of_ordLT_one q hR hf hRf)

#print axioms minimal
end ReductionPlanted
