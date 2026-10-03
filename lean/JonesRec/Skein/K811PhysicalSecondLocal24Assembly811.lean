import JonesRec.Skein.K811PhysicalSecondLocal24Guards811
import JonesRec.Holonomic.PhysicalSecondLocalRational
import Mathlib.Tactic.FinCases

namespace JonesRec.Skein.K811PhysicalSecondLocal24Assembly811
open JonesRec.Holonomic
open K811PhysicalSecondLocal24Data811 K811PhysicalSecondLocal24Polynomial811
open scoped BigOperators
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node0_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode0 v N Y Z = (p0 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  constructor <;> simp [originalNode0,p0,p1]

theorem node1_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode1 v N Y Z = (p1 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  constructor <;> simp [originalNode1,p1,p1]

theorem common_nonzero (v N Y Z : K) (h : OriginalRegular v N Y Z) : p1 v N Y Z ≠ 0 := by
  rw [factorCommon]
  exact one_ne_zero

theorem original_signed_identity (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    (∑ i : Fin 1, originalSignedTerms v N Y Z i)=0 := by
  have hr0 := node0_reduced v N Y Z h
  have hb (i : Fin 1) : finalDenominators v N Y Z i ≠ 0 := by
    fin_cases i
    · exact hr0.2
  have hc (i : Fin 1) : finalDenominators v N Y Z i*finalQuotients v N Y Z i = p1 v N Y Z := by
    fin_cases i
    · exact common0 v N Y Z
  have hz : (∑ i : Fin 1, finalNumerators v N Y Z i*finalQuotients v N Y Z i)=0 := by
    simpa [finalNumerators,finalQuotients,Fin.sum_univ_succ,add_assoc] using cleared_sum v N Y Z
  have hs := FirstFluxCommonDenominator.finite_sum
    (finalNumerators v N Y Z) (finalDenominators v N Y Z) (finalQuotients v N Y Z)
    (p1 v N Y Z) hb (common_nonzero v N Y Z h) hc
  rw [hz,zero_div] at hs
  simpa [originalSignedTerms,finalNumerators,finalDenominators,Fin.sum_univ_succ,
    hr0.1,neg_div] using hs

theorem literal_coefficient_at [Algebra ℚ K] (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2 < n) :
    (∑ i : Fin 1, originalSignedTerms v (v^n) ((v^k2)^2) ((v^k3)^2) i)=0 :=
  original_signed_identity _ _ _ _ (K811PhysicalSecondLocal24Guards811.original_regular_at v hv n k2 k3 hk)

#print axioms common_nonzero
#print axioms original_signed_identity
#print axioms literal_coefficient_at
#print axioms node0_reduced
#print axioms node1_reduced
end JonesRec.Skein.K811PhysicalSecondLocal24Assembly811
