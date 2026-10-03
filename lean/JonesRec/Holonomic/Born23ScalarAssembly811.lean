import JonesRec.Holonomic.Born23CoefficientRecipes811
import JonesRec.Holonomic.Born23ScalarGuards811

/-! The selected original scalar laws on the actual joint-born chart.
All original rational term and common-denominator guards are discharged;
no assertion is made about the retained raw preproduct source guards. -/
namespace JonesRec.Holonomic.Born23ScalarAssembly811
open Recon.PolynomialCircuit JonesRec.Ore.Check.A811Born23Scalar
open Born23CoefficientRecipes811 Born23FluxFactors811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem original_scalar_sum (v N X : K) (h : Regular v N X)
    (r : Fin 3) (c : Fin 2) : ∑ i, originalTerm v N X r c i=0 := by
  fin_cases r <;> fin_cases c
  · exact FULLINCIDENT_N_2_C1.original_rational_algebra_at_one
        ![v,N,X] (Born23ScalarGuards811.N61.original_denominators_ne v N X h)
        (Born23ScalarGuards811.N61.original_common_ne v N X h)
  · exact FULLINCIDENT_N_2_C3.original_rational_algebra_at_one
        ![v,N,X] (Born23ScalarGuards811.N63.original_denominators_ne v N X h)
        (Born23ScalarGuards811.N63.original_common_ne v N X h)
  · apply Finset.sum_eq_zero
    intro i _
    fin_cases i <;> simp [originalTerm,originalNumerator,
      FULLINCIDENT_N_8_C1.originalNumeratorCircuits,FULLINCIDENT_N_8_C1.p1,eval]
  · exact FULLINCIDENT_N_8_C3.original_rational_algebra_at_one
        ![v,N,X] (Born23ScalarGuards811.N87.original_denominators_ne v N X h)
        (Born23ScalarGuards811.N87.original_common_ne v N X h)
  · apply Finset.sum_eq_zero
    intro i _
    fin_cases i <;> simp [originalTerm,originalNumerator,
      FULLINCIDENT_N_11_C1.originalNumeratorCircuits,FULLINCIDENT_N_11_C1.p1,eval]
  · exact FULLINCIDENT_N_11_C3.original_rational_algebra_at_one
        ![v,N,X] (Born23ScalarGuards811.N99.original_denominators_ne v N X h)
        (Born23ScalarGuards811.N99.original_common_ne v N X h)

theorem original_term_support (v N X : K) (r : Fin 3) (c : Fin 2) (i : Fin 19)
    (hi : i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 8 ∧ i ≠ 14 ∧ i ≠ 17 ∧ i ≠ 18) :
    originalTerm v N X r c i=0 := by
  fin_cases r <;> fin_cases c <;> fin_cases i <;>
    simp_all [originalTerm,originalNumerator,
      FULLINCIDENT_N_2_C1.originalNumeratorCircuits,FULLINCIDENT_N_2_C1.p2,
      FULLINCIDENT_N_2_C3.originalNumeratorCircuits,FULLINCIDENT_N_2_C3.p2,
      FULLINCIDENT_N_8_C1.originalNumeratorCircuits,FULLINCIDENT_N_8_C1.p1,
      FULLINCIDENT_N_8_C3.originalNumeratorCircuits,FULLINCIDENT_N_8_C3.p2,
      FULLINCIDENT_N_11_C1.originalNumeratorCircuits,FULLINCIDENT_N_11_C1.p1,
      FULLINCIDENT_N_11_C3.originalNumeratorCircuits,FULLINCIDENT_N_11_C3.p2,eval]

theorem original_scalar_reduced (v N X : K) (h : Regular v N X)
    (r : Fin 3) (c : Fin 2) :
    originalTerm v N X r c 0+originalTerm v N X r c 2+
      originalTerm v N X r c 4+originalTerm v N X r c 5+
      originalTerm v N X r c 8+originalTerm v N X r c 14+
      originalTerm v N X r c 17+originalTerm v N X r c 18=0 := by
  have hsum := original_scalar_sum v N X h r c
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
  change originalTerm v N X r c 0+(originalTerm v N X r c 1+(originalTerm v N X r c 2+(originalTerm v N X r c 3+(originalTerm v N X r c 4+(originalTerm v N X r c 5+(originalTerm v N X r c 6+(originalTerm v N X r c 7+(originalTerm v N X r c 8+(originalTerm v N X r c 9+(originalTerm v N X r c 10+(originalTerm v N X r c 11+(originalTerm v N X r c 12+(originalTerm v N X r c 13+(originalTerm v N X r c 14+(originalTerm v N X r c 15+(originalTerm v N X r c 16+(originalTerm v N X r c 17+(originalTerm v N X r c 18))))))))))))))))))=0 at hsum
  have h1 := original_term_support v N X r c 1 (by decide)
  have h3 := original_term_support v N X r c 3 (by decide)
  have h6 := original_term_support v N X r c 6 (by decide)
  have h7 := original_term_support v N X r c 7 (by decide)
  have h9 := original_term_support v N X r c 9 (by decide)
  have h10 := original_term_support v N X r c 10 (by decide)
  have h11 := original_term_support v N X r c 11 (by decide)
  have h12 := original_term_support v N X r c 12 (by decide)
  have h13 := original_term_support v N X r c 13 (by decide)
  have h15 := original_term_support v N X r c 15 (by decide)
  have h16 := original_term_support v N X r c 16 (by decide)
  simp only [h1,h3,h6,h7,h9,h10,h11,h12,h13,h15,h16,add_zero,zero_add] at hsum
  linear_combination hsum

#print axioms original_scalar_sum
#print axioms original_term_support
#print axioms original_scalar_reduced
end
end JonesRec.Holonomic.Born23ScalarAssembly811
