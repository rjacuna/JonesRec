import JonesRec.Holonomic.GuessedOperatorBudget

namespace JonesRec.Holonomic.TowerOre
open Polynomial SkewPolynomial JonesRec.Ore PolynomialOreAction
noncomputable section
variable {K F : Type*} [Field K] [Field F] {r : ℕ}
  {φ : PolyTower.ring K[X] r →+* F} {q : F}

/-- A forward indexing shift is an Ore action. This conservative budget reuses
the generic action closure; it does not search for another recurrence. -/
theorem HasRecurrenceBudget.shift
    (hφ : Function.Injective φ) (hq : q ≠ 0)
    (hbase : TowerBaseHeight.Bounded r φ q B)
    {f : ℕ → F} {a : RecurrenceBudget} (hf : HasRecurrenceBudget φ q hq f a)
    (s : ℕ) : HasRecurrenceBudget φ q hq (fun n => f (n+s))
      (a.applyOperator B s 0 0) := by
  let G : Op q := SkewPolynomial.monomial s 1
  have hG : G ≠ 0 := by
    intro hz
    have hh := congrArg (fun P : Op q => P.coeff s) hz
    simpa [G,SkewPolynomial.coeff_monomial] using hh
  have hGo : OrdLT G (s+1) := by
    intro j hj
    simp [G,SkewPolynomial.coeff_monomial,show s ≠ j by omega]
  have hGD : CoeffQBound G 0 := by
    intro j
    simp only [G,SkewPolynomial.coeff_monomial]
    split_ifs <;> simp
  have hGH : ∀ j k, TowerBaseHeight.Bounded r φ
      (((QPolynomial.ofPoly q).symm (G.coeff j)).coeff k) 0 := by
    intro j k
    simp only [G,SkewPolynomial.coeff_monomial]
    split_ifs
    · simp only [map_one,Polynomial.coeff_one]
      split_ifs
      · exact TowerBaseHeight.one r φ
      · exact TowerBaseHeight.zero r φ
    · simpa only [map_zero,Polynomial.coeff_zero] using TowerBaseHeight.zero r φ
  have hh := hf.apply_operator hφ hq hbase G s 0 0 hG hGo hGD hGH
  have he : act q hq G f = fun n => f (n+s) := by
    funext n
    rw [PolynomialOreAction.act_monomial]
    change QPolynomial.eval q ((QPolynomial.ofPoly q) 1) n * f (n+s) = _
    rw [QPolynomial.eval_ofPoly]
    simp
  rwa [he] at hh
end
end JonesRec.Holonomic.TowerOre
#print axioms JonesRec.Holonomic.TowerOre.HasRecurrenceBudget.shift
