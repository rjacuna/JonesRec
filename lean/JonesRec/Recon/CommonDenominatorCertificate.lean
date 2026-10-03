import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-! Finite rational identities assembled without multiplying all denominators.
Each original denominator is retained and its common-denominator multiplier is
checked separately. This is coefficient algebra, not an annihilation premise.
-/
namespace JonesRec.Recon.CommonDenominatorCertificate
open scoped BigOperators

variable {K : Type*} [Field K]

theorem fraction_eq (a b m D : K) (hD : D ≠ 0) (hm : b * m = D) :
    a / b = (a * m) / D := by
  have hb : b ≠ 0 := by
    intro hz
    apply hD
    rw [← hm, hz, zero_mul]
  apply (div_eq_div_iff hb hD).2
  rw [← hm]
  ring

/-- A common denominator introduces no new pole if it divides the product of
the explicitly guarded original denominators. -/
theorem denominator_ne_zero {ι : Type*} [Fintype ι] (b : ι → K) (D g : K)
    (hb : ∀ i, b i ≠ 0) (hg : D * g = ∏ i, b i) : D ≠ 0 := by
  intro hD
  have hp : (∏ i, b i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hb i)
  apply hp
  rw [← hg, hD, zero_mul]

theorem sum_eq {ι : Type*} [Fintype ι] (a b m : ι → K) (D : K)
    (hD : D ≠ 0) (hm : ∀ i, b i * m i = D) :
    (∑ i, a i / b i) = (∑ i, a i * m i) / D := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  exact fraction_eq _ _ _ _ hD (hm i)

theorem sum_eq_zero {ι : Type*} [Fintype ι] (a b m : ι → K) (D : K)
    (hD : D ≠ 0) (hm : ∀ i, b i * m i = D)
    (hn : (∑ i, a i * m i) = 0) : (∑ i, a i / b i) = 0 := by
  rw [sum_eq a b m D hD hm, hn, zero_div]

theorem products_eq_zero {ι : Type*} [Fintype ι]
    (a b c d m : ι → K) (D : K) (hD : D ≠ 0)
    (hm : ∀ i, (b i * d i) * m i = D)
    (hn : (∑ i, (a i * c i) * m i) = 0) :
    (∑ i, (a i / b i) * (c i / d i)) = 0 := by
  simp_rw [div_mul_div_comm]
  exact sum_eq_zero (fun i => a i * c i) (fun i => b i * d i) m D hD hm hn

#print axioms fraction_eq
#print axioms denominator_ne_zero
#print axioms sum_eq_zero
#print axioms products_eq_zero
end JonesRec.Recon.CommonDenominatorCertificate
