import JonesRec.Skein.K811PhysicalTerminalBalances
import JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811
namespace JonesRec.Skein.K811PhysicalTerminalCanonicalFractions
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem coefficient0 (v N Z : K) : Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue0 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p12 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p13 := by
  unfold Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue0
  congr 1
  all_goals simp only [Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly71,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly72,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly71part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly71part1,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly72part0,K811PhysicalTerminalBalances.p12,K811PhysicalTerminalBalances.p13,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
#print axioms coefficient0
theorem coefficient1 (v N Z : K) : Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue1 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p20 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p21 := by
  unfold Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue1
  congr 1
  all_goals simp only [Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly50,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly51,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly50part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly50part1,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly51part0,K811PhysicalTerminalBalances.p20,K811PhysicalTerminalBalances.p21,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
#print axioms coefficient1
theorem coefficient2 (v N Z : K) : Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue2 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p23 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p24 := by
  unfold Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue2
  congr 1
  all_goals simp only [Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly106,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly52,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly52part0,K811PhysicalTerminalBalances.p23,K811PhysicalTerminalBalances.p24,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
#print axioms coefficient2
theorem coefficient3 (v N Z : K) : Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue3 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p23 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p24 := by
  unfold Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue3
  congr 1
  all_goals simp only [Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly106,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly52,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly52part0,K811PhysicalTerminalBalances.p23,K811PhysicalTerminalBalances.p24,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
#print axioms coefficient3
theorem coefficient4 (v N Z : K) : Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue4 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p20 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p21 := by
  unfold Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue4
  congr 1
  all_goals simp only [Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly50,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly51,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly50part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly50part1,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly51part0,K811PhysicalTerminalBalances.p20,K811PhysicalTerminalBalances.p21,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
#print axioms coefficient4
theorem coefficient5 (v N Z : K) : Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue5 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p12 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p13 := by
  unfold Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue5
  congr 1
  all_goals simp only [Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly71,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly72,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly71part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly71part1,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly72part0,K811PhysicalTerminalBalances.p12,K811PhysicalTerminalBalances.p13,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
#print axioms coefficient5
theorem coefficient6 (v N Z : K) : Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue6 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p49 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p50 := by
  unfold Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue6
  congr 1
  all_goals simp only [Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly445,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly446,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly445part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly446part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly446part1,K811PhysicalTerminalBalances.p49,K811PhysicalTerminalBalances.p50,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
#print axioms coefficient6
theorem coefficient7 (v N Z : K) : Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue7 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p57 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p58 := by
  unfold Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue7
  congr 1
  all_goals simp only [Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly257,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly258,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly257part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly258part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly258part1,K811PhysicalTerminalBalances.p57,K811PhysicalTerminalBalances.p58,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
#print axioms coefficient7
theorem coefficient8 (v N Z : K) : Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue8 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p23 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p24 := by
  unfold Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue8
  congr 1
  all_goals simp only [Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly106,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly52,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly52part0,K811PhysicalTerminalBalances.p23,K811PhysicalTerminalBalances.p24,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
#print axioms coefficient8
theorem coefficient9 (v N Z : K) : Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue9 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p23 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p24 := by
  unfold Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue9
  congr 1
  all_goals simp only [Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly106,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly52,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly52part0,K811PhysicalTerminalBalances.p23,K811PhysicalTerminalBalances.p24,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
#print axioms coefficient9
theorem coefficient10 (v N Z : K) : Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue10 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p71 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p72 := by
  unfold Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue10
  congr 1
  all_goals simp only [Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly448,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly434,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly448part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly448part1,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly434part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly434part1,K811PhysicalTerminalBalances.p71,K811PhysicalTerminalBalances.p72,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
#print axioms coefficient10
theorem coefficient11 (v N Z : K) : Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue11 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p71 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p72 := by
  unfold Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue11
  congr 1
  all_goals simp only [Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly448,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly434,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly448part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly448part1,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly434part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly434part1,K811PhysicalTerminalBalances.p71,K811PhysicalTerminalBalances.p72,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
#print axioms coefficient11
def fractions12 (v N Z : K) : Fin 12 → K := ![Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p12 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p13,Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p20 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p21,Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p23 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p24,Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p23 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p24,Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p20 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p21,Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p12 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p13,Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p49 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p50,Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p57 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p58,Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p23 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p24,Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p23 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p24,Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p71 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p72,Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p71 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p72]
theorem vector_binding (v N Z : K) : Holonomic.PhysicalSecondPrimitiveTopCoefficients811.canonicalTop12 v N Z = fractions12 v N Z := by
  funext j
  fin_cases j
  · change Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue0 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p12 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p13
    exact coefficient0 v N Z
  · change Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue1 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p20 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p21
    exact coefficient1 v N Z
  · change Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue2 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p23 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p24
    exact coefficient2 v N Z
  · change Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue3 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p23 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p24
    exact coefficient3 v N Z
  · change Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue4 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p20 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p21
    exact coefficient4 v N Z
  · change Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue5 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p12 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p13
    exact coefficient5 v N Z
  · change Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue6 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p49 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p50
    exact coefficient6 v N Z
  · change Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue7 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p57 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p58
    exact coefficient7 v N Z
  · change Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue8 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p23 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p24
    exact coefficient8 v N Z
  · change Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue9 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p23 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p24
    exact coefficient9 v N Z
  · change Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue10 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p71 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p72
    exact coefficient10 v N Z
  · change Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue11 v N Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p71 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p72
    exact coefficient11 v N Z
#print axioms vector_binding
end
end JonesRec.Skein.K811PhysicalTerminalCanonicalFractions
