import JonesRec.Holonomic.PhysicalSecondLocal04Guards811
import JonesRec.Holonomic.PhysicalSecondLocalRational
import Mathlib.Tactic.FinCases

namespace JonesRec.Holonomic.PhysicalSecondLocal04Assembly811
open PhysicalSecondLocal04Data811 PhysicalSecondLocal04Polynomial811
open scoped BigOperators
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem node0_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode0 v N Y Z = (p0 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  constructor <;> simp [originalNode0,p0,p1]

theorem node1_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode1 v N Y Z = (p1 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  constructor <;> simp [originalNode1,p1,p1]

theorem node2_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode2 v N Y Z = (p2 v N Y Z)/(p3 v N Y Z) ∧ p3 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard3
    (node2_num v N Y Z) (node2_den v N Y Z)

theorem node3_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode3 v N Y Z = (p5 v N Y Z)/(p6 v N Y Z) ∧ p6 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard6
    (node3_num v N Y Z) (node3_den v N Y Z)

theorem node4_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode4 v N Y Z = (p1 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard1
    (node4_num v N Y Z) (node4_den v N Y Z)

theorem node5_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode5 v N Y Z = (p5 v N Y Z)/(p6 v N Y Z) ∧ p6 v N Y Z ≠ 0 := by
  have ha := node3_reduced v N Y Z h
  have hb := node4_reduced v N Y Z h
  rw [originalNode5,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node5_num v N Y Z) (node5_den v N Y Z)

theorem node6_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode6 v N Y Z = (p8 v N Y Z)/(p9 v N Y Z) ∧ p9 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard9
    (node6_num v N Y Z) (node6_den v N Y Z)

theorem node7_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode7 v N Y Z = (p11 v N Y Z)/(p12 v N Y Z) ∧ p12 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard12
    (node7_num v N Y Z) (node7_den v N Y Z)

theorem node8_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode8 v N Y Z = (p8 v N Y Z)/(p14 v N Y Z) ∧ p14 v N Y Z ≠ 0 := by
  have ha := node6_reduced v N Y Z h
  have hb := node7_reduced v N Y Z h
  rw [originalNode8,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node8_num v N Y Z) (node8_den v N Y Z)

theorem common_nonzero (v N Y Z : K) (h : OriginalRegular v N Y Z) : p14 v N Y Z ≠ 0 := by
  rw [factorCommon]
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 10 h.atom0) (mul_ne_zero (pow_ne_zero 14 h.atom1) (pow_ne_zero 1 h.atom2))) (mul_ne_zero (pow_ne_zero 1 h.atom3) (mul_ne_zero (pow_ne_zero 1 h.atom4) (pow_ne_zero 1 h.atom5))))

theorem original_signed_identity (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    (∑ i : Fin 3, originalSignedTerms v N Y Z i)=0 := by
  have hr5 := node5_reduced v N Y Z h
  have hr8 := node8_reduced v N Y Z h
  have hr2 := node2_reduced v N Y Z h
  have hb (i : Fin 3) : finalDenominators v N Y Z i ≠ 0 := by
    fin_cases i
    · exact hr5.2
    · exact hr8.2
    · exact hr2.2
  have hc (i : Fin 3) : finalDenominators v N Y Z i*finalQuotients v N Y Z i = p14 v N Y Z := by
    fin_cases i
    · exact common0 v N Y Z
    · exact common1 v N Y Z
    · exact common2 v N Y Z
  have hz : (∑ i : Fin 3, finalNumerators v N Y Z i*finalQuotients v N Y Z i)=0 := by
    simpa [finalNumerators,finalQuotients,Fin.sum_univ_succ,add_assoc] using cleared_sum v N Y Z
  have hs := FirstFluxCommonDenominator.finite_sum
    (finalNumerators v N Y Z) (finalDenominators v N Y Z) (finalQuotients v N Y Z)
    (p14 v N Y Z) hb (common_nonzero v N Y Z h) hc
  rw [hz,zero_div] at hs
  simpa [originalSignedTerms,finalNumerators,finalDenominators,Fin.sum_univ_succ,
    hr5.1,hr8.1,hr2.1,neg_div] using hs

theorem literal_coefficient_at [Algebra ℚ K] (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2 < n) :
    (∑ i : Fin 3, originalSignedTerms v (v^n) ((v^k2)^2) ((v^k3)^2) i)=0 :=
  original_signed_identity _ _ _ _ (PhysicalSecondLocal04Guards811.original_regular_at v hv n k2 k3 hk)

#print axioms common_nonzero
#print axioms original_signed_identity
#print axioms literal_coefficient_at
#print axioms node0_reduced
#print axioms node1_reduced
#print axioms node2_reduced
#print axioms node3_reduced
#print axioms node4_reduced
#print axioms node5_reduced
#print axioms node6_reduced
#print axioms node7_reduced
#print axioms node8_reduced
end JonesRec.Holonomic.PhysicalSecondLocal04Assembly811
