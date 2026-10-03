import JonesRec.Holonomic.PhysicalSecondLocal00Guards811
import JonesRec.Holonomic.PhysicalSecondLocalRational
import Mathlib.Tactic.FinCases

namespace JonesRec.Holonomic.PhysicalSecondLocal00Assembly811
open PhysicalSecondLocal00Data811 PhysicalSecondLocal00Polynomial811
open scoped BigOperators
variable {K : Type*} [Field K]

/-- Per-node cancellation proves the common denominator regular from the
two original leaf denominators, retaining the original evaluation domain. -/
theorem node8_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    (p8 v N Y Z/p9 v N Y Z)*(p11 v N Y Z/p12 v N Y Z) =
      p8 v N Y Z/p14 v N Y Z ∧ p14 v N Y Z ≠ 0 :=
  PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ h.leaf6 h.leaf7
    (node8_num v N Y Z) (node8_den v N Y Z)

/-- The exact original coordinate00 coefficient identity; no source transport
or source vanishing is an input. This class covers literal coordinates0,1,16,17. -/
theorem literal_coefficient (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    p2 v N Y Z/p3 v N Y Z =
      (p5 v N Y Z/p6 v N Y Z)*(p1 v N Y Z/p1 v N Y Z)+
      (p8 v N Y Z/p9 v N Y Z)*(p11 v N Y Z/p12 v N Y Z) := by
  have hr := node8_reduced v N Y Z h
  have hb (i : Fin 3) : finalDenominators v N Y Z i ≠ 0 := by
    fin_cases i
    · exact h.leaf3
    · exact hr.2
    · exact h.leaf2
  have hc (i : Fin 3) : finalDenominators v N Y Z i*finalQuotients v N Y Z i = p14 v N Y Z := by
    fin_cases i
    · exact common0 v N Y Z
    · exact common1 v N Y Z
    · exact common2 v N Y Z
  have hs := FirstFluxCommonDenominator.finite_sum
    (finalNumerators v N Y Z) (finalDenominators v N Y Z) (finalQuotients v N Y Z)
    (p14 v N Y Z) hb hr.2 hc
  have hzero : (∑ i : Fin 3, finalNumerators v N Y Z i*finalQuotients v N Y Z i)=0 := by
    simpa [finalNumerators,finalQuotients,Fin.sum_univ_succ,add_assoc] using cleared_sum v N Y Z
  rw [hzero,zero_div] at hs
  have hz : p5 v N Y Z/p6 v N Y Z+p8 v N Y Z/p14 v N Y Z-p2 v N Y Z/p3 v N Y Z=0 := by
    simpa [finalNumerators,finalDenominators,finalQuotients,Fin.sum_univ_succ,
      add_assoc,neg_div,sub_eq_add_neg] using hs
  rw [hr.1]
  simp only [p1,div_self one_ne_zero,mul_one]
  linear_combination -hz

theorem literal_coefficient_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) :
    p2 v (v^n) ((v^k2)^2) ((v^k3)^2)/p3 v (v^n) ((v^k2)^2) ((v^k3)^2) =
      (p5 v (v^n) ((v^k2)^2) ((v^k3)^2)/p6 v (v^n) ((v^k2)^2) ((v^k3)^2))*
        (p1 v (v^n) ((v^k2)^2) ((v^k3)^2)/p1 v (v^n) ((v^k2)^2) ((v^k3)^2))+
      (p8 v (v^n) ((v^k2)^2) ((v^k3)^2)/p9 v (v^n) ((v^k2)^2) ((v^k3)^2))*
        (p11 v (v^n) ((v^k2)^2) ((v^k3)^2)/p12 v (v^n) ((v^k2)^2) ((v^k3)^2)) :=
  literal_coefficient _ _ _ _ (PhysicalSecondLocal00Guards811.original_regular_at v n k2 k3)

#print axioms node8_reduced
#print axioms literal_coefficient
#print axioms literal_coefficient_at
end JonesRec.Holonomic.PhysicalSecondLocal00Assembly811
