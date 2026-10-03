import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P0
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P1
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P2
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P3
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P4
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P5
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P6
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P7
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P8
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P9
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P10
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P11
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P12
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P13
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P14
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P15
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P16
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P17
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P18
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P19
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P20
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P21
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P22
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P23
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P24
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P25
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P26
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P27
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P28
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E0
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E1
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E2
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E4
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E5
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E6
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E7
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E8
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E9
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E10
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E11

/-! Assemble the literal four-coordinate first difference and its negative
embedding using only cached fraction products and common-denominator sums.
The original endpoint domain excludes no X=N^2 point. No source vanishing
or annihilation assumption enters these coefficient identities. -/
namespace JonesRec.Holonomic.TerminalFirstDeltaAssembly811
open TerminalFirstRecipes811 TerminalFirstDifferenceRecipes811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

/-- The original four-coordinate difference agrees with the retained exact
canceled fractions before its two-coordinate embedding is contracted. -/
theorem difference_binding (v N X : K) (h : Regular v N X) (r : Fin 2) :
    (-dividedFlux4 v N X r) ᵥ* unweightedPair4 v N X-physicalFlux4 v N X r=
      differenceRow4 v N X r := by
  funext c
  fin_cases r <;> fin_cases c
  · have hs : (-(originalValue v N X 8))*(originalValue v N X 46) + -(originalValue v N X 0)=value2 v N X := by
      rw [TerminalFirstDifferenceProducts811.P0.product_binding v N X h,
        TerminalFirstDifferenceProducts811.P1.product_binding v N X h]
      exact TerminalFirstDifferenceCommon811.E0.reduced_sum v N X h
    simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,Pi.neg_apply,Pi.sub_apply,
      physicalFlux4,physicalFlux4Ids,physicalFlux4Ids0,physicalFlux4Ids1,
      dividedFlux4,dividedFlux4Ids,dividedFlux4Ids0,dividedFlux4Ids1,
      unweightedPair4,unweightedPair4Ids,unweightedPair4Ids0,unweightedPair4Ids1,
      unweightedPair4Ids2,unweightedPair4Ids3,differenceRow4,valueOpt,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hs
  · have hs : (-(originalValue v N X 8))*(originalValue v N X 47) + (-(originalValue v N X 9))*(originalValue v N X 50) + -(originalValue v N X 1)=value6 v N X := by
      rw [TerminalFirstDifferenceProducts811.P2.product_binding v N X h,
        TerminalFirstDifferenceProducts811.P3.product_binding v N X h,
        TerminalFirstDifferenceProducts811.P4.product_binding v N X h]
      exact TerminalFirstDifferenceCommon811.E1.reduced_sum v N X h
    simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,Pi.neg_apply,Pi.sub_apply,
      physicalFlux4,physicalFlux4Ids,physicalFlux4Ids0,physicalFlux4Ids1,
      dividedFlux4,dividedFlux4Ids,dividedFlux4Ids0,dividedFlux4Ids1,
      unweightedPair4,unweightedPair4Ids,unweightedPair4Ids0,unweightedPair4Ids1,
      unweightedPair4Ids2,unweightedPair4Ids3,differenceRow4,valueOpt,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hs
  · have hs : (-(originalValue v N X 8))*(originalValue v N X 48) + (-(originalValue v N X 10))*(originalValue v N X 52) + -(originalValue v N X 2)=value10 v N X := by
      rw [TerminalFirstDifferenceProducts811.P5.product_binding v N X h,
        TerminalFirstDifferenceProducts811.P6.product_binding v N X h,
        TerminalFirstDifferenceProducts811.P7.product_binding v N X h]
      exact TerminalFirstDifferenceCommon811.E2.reduced_sum v N X h
    simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,Pi.neg_apply,Pi.sub_apply,
      physicalFlux4,physicalFlux4Ids,physicalFlux4Ids0,physicalFlux4Ids1,
      dividedFlux4,dividedFlux4Ids,dividedFlux4Ids0,dividedFlux4Ids1,
      unweightedPair4,unweightedPair4Ids,unweightedPair4Ids0,unweightedPair4Ids1,
      unweightedPair4Ids2,unweightedPair4Ids3,differenceRow4,valueOpt,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hs
  · have hs : (-(originalValue v N X 8))*(originalValue v N X 49) + (-(originalValue v N X 9))*(originalValue v N X 51) + (-(originalValue v N X 10))*(originalValue v N X 53) + (-(originalValue v N X 11))*(originalValue v N X 54) + -(originalValue v N X 3)=value16 v N X := by
      rw [TerminalFirstDifferenceProducts811.P8.product_binding v N X h,
        TerminalFirstDifferenceProducts811.P9.product_binding v N X h,
        TerminalFirstDifferenceProducts811.P10.product_binding v N X h,
        TerminalFirstDifferenceProducts811.P11.product_binding v N X h,
        TerminalFirstDifferenceProducts811.P12.product_binding v N X h]
      exact TerminalFirstDifferenceCommon811.E3.reduced_sum v N X h
    simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,Pi.neg_apply,Pi.sub_apply,
      physicalFlux4,physicalFlux4Ids,physicalFlux4Ids0,physicalFlux4Ids1,
      dividedFlux4,dividedFlux4Ids,dividedFlux4Ids0,dividedFlux4Ids1,
      unweightedPair4,unweightedPair4Ids,unweightedPair4Ids0,unweightedPair4Ids1,
      unweightedPair4Ids2,unweightedPair4Ids3,differenceRow4,valueOpt,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hs
  · have hs : (0 : K)=value21 v N X := by
      exact TerminalFirstDifferenceCommon811.E6.reduced_sum v N X h
    simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,Pi.neg_apply,Pi.sub_apply,
      physicalFlux4,physicalFlux4Ids,physicalFlux4Ids0,physicalFlux4Ids1,
      dividedFlux4,dividedFlux4Ids,dividedFlux4Ids0,dividedFlux4Ids1,
      unweightedPair4,unweightedPair4Ids,unweightedPair4Ids0,unweightedPair4Ids1,
      unweightedPair4Ids2,unweightedPair4Ids3,differenceRow4,valueOpt,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hs
  · have hs : (0 : K)=value21 v N X := by
      exact TerminalFirstDifferenceCommon811.E7.reduced_sum v N X h
    simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,Pi.neg_apply,Pi.sub_apply,
      physicalFlux4,physicalFlux4Ids,physicalFlux4Ids0,physicalFlux4Ids1,
      dividedFlux4,dividedFlux4Ids,dividedFlux4Ids0,dividedFlux4Ids1,
      unweightedPair4,unweightedPair4Ids,unweightedPair4Ids0,unweightedPair4Ids1,
      unweightedPair4Ids2,unweightedPair4Ids3,differenceRow4,valueOpt,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hs
  · have hs : (-(originalValue v N X 28))*(originalValue v N X 52) + -(originalValue v N X 24)=value24 v N X := by
      rw [TerminalFirstDifferenceProducts811.P19.product_binding v N X h,
        TerminalFirstDifferenceProducts811.P20.product_binding v N X h]
      exact TerminalFirstDifferenceCommon811.E8.reduced_sum v N X h
    simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,Pi.neg_apply,Pi.sub_apply,
      physicalFlux4,physicalFlux4Ids,physicalFlux4Ids0,physicalFlux4Ids1,
      dividedFlux4,dividedFlux4Ids,dividedFlux4Ids0,dividedFlux4Ids1,
      unweightedPair4,unweightedPair4Ids,unweightedPair4Ids0,unweightedPair4Ids1,
      unweightedPair4Ids2,unweightedPair4Ids3,differenceRow4,valueOpt,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hs
  · have hs : (-(originalValue v N X 28))*(originalValue v N X 53) + (-(originalValue v N X 29))*(originalValue v N X 54) + -(originalValue v N X 25)=value28 v N X := by
      rw [TerminalFirstDifferenceProducts811.P21.product_binding v N X h,
        TerminalFirstDifferenceProducts811.P22.product_binding v N X h,
        TerminalFirstDifferenceProducts811.P23.product_binding v N X h]
      exact TerminalFirstDifferenceCommon811.E9.reduced_sum v N X h
    simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,Pi.neg_apply,Pi.sub_apply,
      physicalFlux4,physicalFlux4Ids,physicalFlux4Ids0,physicalFlux4Ids1,
      dividedFlux4,dividedFlux4Ids,dividedFlux4Ids0,dividedFlux4Ids1,
      unweightedPair4,unweightedPair4Ids,unweightedPair4Ids0,unweightedPair4Ids1,
      unweightedPair4Ids2,unweightedPair4Ids3,differenceRow4,valueOpt,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hs

/-- Embed the retained canceled difference into the two actual first-state
coordinates, with each original rational target preserved by its binding. -/
theorem embedding_binding (v N X : K) (h : Regular v N X) (r : Fin 2) :
    differenceRow4 v N X r ᵥ* negativeEmbedding4 v N X=
      effectiveIntegrand2 v N X r := by
  funext c
  fin_cases r <;> fin_cases c
  · have hs : (value2 v N X)*(originalValue v N X 64) + (value6 v N X)*(originalValue v N X 65)=originalValue v N X 12 := by
      rw [TerminalFirstDifferenceProducts811.P13.product_binding v N X h,
        TerminalFirstDifferenceProducts811.P14.product_binding v N X h,
        TerminalFirstDifferenceProducts811.P15.product_binding v N X h]
      exact TerminalFirstDifferenceCommon811.E4.reduced_sum v N X h
    simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,differenceRow4,
      negativeEmbedding4,negativeEmbedding4Ids,negativeEmbedding4Ids0,
      negativeEmbedding4Ids1,negativeEmbedding4Ids2,negativeEmbedding4Ids3,
      effectiveIntegrand2,effectiveIntegrand2Ids,effectiveIntegrand2Ids0,
      effectiveIntegrand2Ids1,valueOpt] using hs
  · have hs : (value10 v N X)*(originalValue v N X 64) + (value16 v N X)*(originalValue v N X 65)=originalValue v N X 13 := by
      rw [TerminalFirstDifferenceProducts811.P16.product_binding v N X h,
        TerminalFirstDifferenceProducts811.P17.product_binding v N X h,
        TerminalFirstDifferenceProducts811.P18.product_binding v N X h]
      exact TerminalFirstDifferenceCommon811.E5.reduced_sum v N X h
    simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,differenceRow4,
      negativeEmbedding4,negativeEmbedding4Ids,negativeEmbedding4Ids0,
      negativeEmbedding4Ids1,negativeEmbedding4Ids2,negativeEmbedding4Ids3,
      effectiveIntegrand2,effectiveIntegrand2Ids,effectiveIntegrand2Ids0,
      effectiveIntegrand2Ids1,valueOpt] using hs
  · have hs : (value21 v N X)*(originalValue v N X 64) + (value21 v N X)*(originalValue v N X 65)=0 := by
      rw [TerminalFirstDifferenceProducts811.P24.product_binding v N X h,
        TerminalFirstDifferenceProducts811.P25.product_binding v N X h]
      rw [TerminalFirstDifferenceCommon811.E10.reduced_sum v N X h]
      exact (TerminalFirstDifferenceCommon811.E6.reduced_sum v N X h).symm
    simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,differenceRow4,
      negativeEmbedding4,negativeEmbedding4Ids,negativeEmbedding4Ids0,
      negativeEmbedding4Ids1,negativeEmbedding4Ids2,negativeEmbedding4Ids3,
      effectiveIntegrand2,effectiveIntegrand2Ids,effectiveIntegrand2Ids0,
      effectiveIntegrand2Ids1,valueOpt] using hs
  · have hs : (value24 v N X)*(originalValue v N X 64) + (value28 v N X)*(originalValue v N X 65)=originalValue v N X 30 := by
      rw [TerminalFirstDifferenceProducts811.P26.product_binding v N X h,
        TerminalFirstDifferenceProducts811.P27.product_binding v N X h,
        TerminalFirstDifferenceProducts811.P28.product_binding v N X h]
      exact TerminalFirstDifferenceCommon811.E11.reduced_sum v N X h
    simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,differenceRow4,
      negativeEmbedding4,negativeEmbedding4Ids,negativeEmbedding4Ids0,
      negativeEmbedding4Ids1,negativeEmbedding4Ids2,negativeEmbedding4Ids3,
      effectiveIntegrand2,effectiveIntegrand2Ids,effectiveIntegrand2Ids0,
      effectiveIntegrand2Ids1,valueOpt] using hs

theorem local_delta (v N X : K) (h : Regular v N X) (r : Fin 2) :
    ((-dividedFlux4 v N X r) ᵥ* unweightedPair4 v N X-physicalFlux4 v N X r) ᵥ*
      negativeEmbedding4 v N X=effectiveIntegrand2 v N X r := by
  rw [difference_binding v N X h r,embedding_binding v N X h r]

#print axioms difference_binding
#print axioms embedding_binding
#print axioms local_delta
end
end JonesRec.Holonomic.TerminalFirstDeltaAssembly811
