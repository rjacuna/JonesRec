import JonesRec.Holonomic.TowerRecurrenceBudget
import JonesRec.Holonomic.BudgetRecurrenceWindow

/-! Quantitative boundary polynomial weights. The weight's coefficients need
no height bound: each is a constant scalar and cancels from its recurrence.
Only the Q-degree and the base parameter height enter the resulting budget. -/
namespace JonesRec.Holonomic.TowerOre
open Polynomial SkewPolynomial JonesRec.Ore PolynomialOreAction
noncomputable section
variable {K F : Type*} [Field K] [Field F] {r : ℕ}
  {φ : PolyTower.ring K[X] r →+* F} {q : F}

lemma HasRecurrenceBudget.const_mul (hq : q ≠ 0) {f : ℕ → F}
    {b : RecurrenceBudget} (hf : HasRecurrenceBudget φ q hq f b) (a : F) :
    HasRecurrenceBudget φ q hq (fun n => a*f n) b := by
  obtain ⟨P,hP,hPo,hPD,hPH,hPf⟩ := hf
  refine ⟨P,hP,hPo,hPD,hPH,?_⟩
  intro n hn
  rw [act_eq_sum_of_ordLT hq P (b.order+1) hPo]
  have he : (∑ i ∈ Finset.range (b.order+1),
      (((QPolynomial.ofPoly q).symm (P.coeff i)).eval (q^n))*(a*f (n+i))) =
      a*act q hq P f n := by
    rw [act_eq_sum_of_ordLT hq P (b.order+1) hPo,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he,hPf n hn,mul_zero]

def geometricBudget (A : ℕ) (b : RecurrenceBudget) : RecurrenceBudget :=
  { b with height := b.height+b.order*A }

theorem HasRecurrenceBudget.geometric_mul (hq : q ≠ 0) {f : ℕ → F}
    {b : RecurrenceBudget} (hf : HasRecurrenceBudget φ q hq f b)
    (a : F) (ha : a ≠ 0) (hA : TowerBaseHeight.Bounded r φ a A) :
    HasRecurrenceBudget φ q hq (fun n => a^n*f n) (geometricBudget A b) := by
  classical
  obtain ⟨P,hP,hPo,hPD,hPH,hPf⟩ := hf
  let c : Fin (b.order+1) → F[X] := fun i =>
    ((QPolynomial.ofPoly q).symm (P.coeff i.val))
  have hc : ∃ i, c i ≠ 0 := by
    by_contra h
    push Not at h
    apply hP
    rw [eq_ofCoefficients_of_ordLT P (b.order+1) hPo,ofCoefficients]
    apply Finset.sum_eq_zero
    intro i _
    change SkewPolynomial.monomial i.val (QPolynomial.ofPoly q (c i)) = 0
    rw [h i,map_zero]
    exact map_zero _
  let z : Fin (b.order+1) → F[X] := fun i => Polynomial.C ((a^i.val)⁻¹)*c i
  have hz : ∃ i, z i ≠ 0 := by
    obtain ⟨i,hi⟩ := hc
    exact ⟨i,mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero (pow_ne_zero i.val ha))) hi⟩
  refine ⟨ofCoefficients q z,ofCoefficients_ne_zero q z hz,?_,?_,?_,?_⟩
  · exact ofCoefficients_ordLT q z
  · apply ofCoefficients_CoeffQBound
    intro i
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hPD i.val)
  · apply ofCoefficients_coefficient_height
    intro i k
    rw [show (z i).coeff k = (a^i.val)⁻¹*(c i).coeff k from by dsimp only [z]; rw [Polynomial.coeff_C_mul]]
    have hh := TowerBaseHeight.mul (TowerBaseHeight.inv (TowerBaseHeight.pow hA i.val)) (hPH i.val k)
    exact TowerBaseHeight.mono hh (by dsimp [geometricBudget]; have := i.isLt; nlinarith)
  · intro n hn
    rw [act_ofCoefficients]
    have he : ∀ i : Fin (b.order+1), (a^i.val)⁻¹*a^(n+i.val)=a^n := by
      intro i
      rw [pow_add]
      calc
        _ = a^n*((a^i.val)⁻¹*a^i.val) := by ring
        _ = a^n := by rw [inv_mul_cancel₀ (pow_ne_zero i.val ha),mul_one]
    have hsum : (∑ i, (z i).eval (q^n)*(a^(n+i.val)*f (n+i.val))) =
        a^n*∑ i, (c i).eval (q^n)*f (n+i.val) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [z]
      rw [Polynomial.eval_mul,Polynomial.eval_C]
      calc
        _ = ((a^i.val)⁻¹*a^(n+i.val))*(c i).eval (q^n)*f (n+i.val) := by ring
        _ = _ := by rw [he]; ring
    rw [hsum]
    have hr : (∑ i, (c i).eval (q^n)*f (n+i.val))=0 := by
      rw [←act_ofCoefficients]
      rw [←eq_ofCoefficients_of_ordLT P (b.order+1) hPo]
      exact hPf n hn
    rw [hr,mul_zero]

def polynomialWeightBudget (B D : ℕ) (b : RecurrenceBudget) : RecurrenceBudget :=
  (geometricBudget (D*B) b).finiteSum B (D+1)

/-- A finite degree bound suffices for a polynomial weight. Its unknown or
large constant coefficients do not enter the recurrence-height budget. -/
theorem HasRecurrenceBudget.polynomial_mul
    (hφ : Function.Injective φ) (hq : q ≠ 0)
    (hbase : TowerBaseHeight.Bounded r φ q B)
    {f : ℕ → F} {b : RecurrenceBudget} (hf : HasRecurrenceBudget φ q hq f b)
    (p : F[X]) (D : ℕ) (hp : p.natDegree ≤ D) :
    HasRecurrenceBudget φ q hq (fun n => p.eval (q^n)*f n)
      (polynomialWeightBudget B D b) := by
  classical
  let g : ℕ → ℕ → F := fun i n => p.coeff i*((q^i)^n*f n)
  have hg : ∀ i ∈ Finset.range (D+1),
      HasRecurrenceBudget φ q hq (g i) (geometricBudget (D*B) b) := by
    intro i hi
    apply HasRecurrenceBudget.const_mul hq
    have hh := hf.geometric_mul hq (q^i) (pow_ne_zero i hq) (TowerBaseHeight.pow hbase i)
    apply HasRecurrenceBudget.mono (b:=geometricBudget (D*B) b) hq hh le_rfl le_rfl le_rfl
    dsimp [geometricBudget]
    have := Finset.mem_range.mp hi
    gcongr
    omega
  have hs := HasRecurrenceBudget.finset_sum hφ hq hbase (Finset.range (D+1)) g
    (geometricBudget (D*B) b) hg
  have he : (∑ i ∈ Finset.range (D+1), g i) = (fun n => p.eval (q^n)*f n) := by
    funext n
    simp only [Finset.sum_apply,g]
    rw [Polynomial.eval_eq_sum_range' (by omega : p.natDegree < D+1),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [←pow_mul,←pow_mul,Nat.mul_comm i n]
    ring
  simpa only [he,Finset.card_range,polynomialWeightBudget] using hs

end
end JonesRec.Holonomic.TowerOre
