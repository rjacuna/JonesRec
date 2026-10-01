import JonesRec.Holonomic.TowerOreWeights
import JonesRec.Holonomic.TowerBudgetWindow

/-! A finite operator space has a residual recurrence budget independent of its
unknown constant scalar parameters. No candidate residual recurrence is input. -/
namespace JonesRec.Holonomic.TowerOre
open Polynomial SkewPolynomial JonesRec.Ore PolynomialOreAction
noncomputable section
variable {K F : Type*} [Field K] [Field F] {r : ℕ}
  {φ : PolyTower.ring K[X] r →+* F} {q : F}

def operatorSpaceBudget (B : ℕ) (b : RecurrenceBudget)
    (k D H count : ℕ) : RecurrenceBudget :=
  (b.applyOperator B k D H).finiteSum B count

/-- Parameter coefficients need no height bound. Only the basis and source
recurrence enter this budget, uniformly across the whole linear family. -/
theorem HasRecurrenceBudget.operator_space {ι : Type*}
    (hφ : Function.Injective φ) (hq : q ≠ 0)
    (hbase : TowerBaseHeight.Bounded r φ q B)
    {f : ℕ → F} {b : RecurrenceBudget}
    (hf : HasRecurrenceBudget φ q hq f b)
    (I : Finset ι) (G : ι → Op q) (c : ι → F)
    (k D H : ℕ)
    (hne : ∀ i ∈ I, G i ≠ 0)
    (horder : ∀ i ∈ I, OrdLT (G i) (k+1))
    (hdegree : ∀ i ∈ I, CoeffQBound (G i) D)
    (hheight : ∀ i ∈ I, ∀ j l, TowerBaseHeight.Bounded r φ
      (((QPolynomial.ofPoly q).symm ((G i).coeff j)).coeff l) H) :
    HasRecurrenceBudget φ q hq
      (fun n => ∑ i ∈ I, c i * act q hq (G i) f n)
      (operatorSpaceBudget B b k D H I.card) := by
  have hh : ∀ i ∈ I, HasRecurrenceBudget φ q hq
      (fun n => c i * act q hq (G i) f n)
      (b.applyOperator B k D H) := by
    intro i hi
    exact (hf.apply_operator hφ hq hbase (G i) k D H
      (hne i hi) (horder i hi) (hdegree i hi) (hheight i hi)).const_mul hq (c i)
  have hs := HasRecurrenceBudget.finset_sum hφ hq hbase I
    (fun i n => c i * act q hq (G i) f n) (b.applyOperator B k D H) hh
  have he : (∑ i ∈ I, fun n => c i * act q hq (G i) f n) =
      (fun n => ∑ i ∈ I, c i * act q hq (G i) f n) := by
    funext n
    simp
  simpa only [he, operatorSpaceBudget] using hs

end
end JonesRec.Holonomic.TowerOre
#print axioms JonesRec.Holonomic.TowerOre.HasRecurrenceBudget.operator_space

namespace JonesRec.Holonomic.RatFuncRecurrenceWindow
open Polynomial SkewPolynomial JonesRec.Ore PolynomialOreAction
noncomputable section

/-- One cutoff works for every constant parameter vector, including families
of arbitrary nullity. This concludes pointwise annihilation at every index. -/
theorem operator_space_iff_windows {ι : Type*}
    (f : ℕ → F) (b : RecurrenceBudget)
    (hf : TowerOre.HasRecurrenceBudget (K:=ℚ) (r:=0)
      (algebraMap ℚ[X] F) q q_ne_zero f b)
    (I : Finset ι) (G : ι → Op (K:=F) q) (c : ι → F)
    (k D H : ℕ)
    (hne : ∀ i ∈ I, G i ≠ 0)
    (horder : ∀ i ∈ I, OrdLT (G i) (k+1))
    (hdegree : ∀ i ∈ I, CoeffQBound (G i) D)
    (hheight : ∀ i ∈ I, ∀ j l, TowerBaseHeight.Bounded 0
      (algebraMap ℚ[X] F)
      (((QPolynomial.ofPoly q).symm ((G i).coeff j)).coeff l) H) :
    (∀ n, (∑ i ∈ I, c i * act q q_ne_zero (G i) f n) = 0) ↔
      ∀ n < budgetCutoff (TowerOre.operatorSpaceBudget 4 b k D H I.card),
        (∑ i ∈ I, c i * act q q_ne_zero (G i) f n) = 0 := by
  have hbase : TowerBaseHeight.Bounded 0 (algebraMap ℚ[X] F) q 4 :=
    (TowerBaseHeight.rank_zero_iff q 4).mpr q_height
  have hs := hf.operator_space (RatFunc.algebraMap_injective ℚ) q_ne_zero
    hbase I G c k D H hne horder hdegree hheight
  exact zero_iff_budget_windows (hs.rank_zero q_ne_zero)

end
end JonesRec.Holonomic.RatFuncRecurrenceWindow
#print axioms JonesRec.Holonomic.RatFuncRecurrenceWindow.operator_space_iff_windows
