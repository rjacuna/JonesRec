import JonesRec.Holonomic.ThirdSourceTensorResidue1Recipe811
import JonesRec.Holonomic.ThirdSourceTensorR1C1Literal811
namespace JonesRec.Holonomic.ThirdSourceTensorResidue1Column1Bindings811
open ThirdSourceTensorResidue1Recipe811 ThirdSourceTensorR1C1Actual811
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
theorem selected6 (v N Z : K) : selectedWeights v N Z 3 = literal_selectedCoefficient6 v N Z := by
  change (Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.pow (.var 2) 2)))))/(Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))))) (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 8))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))))))=_
  unfold literal_selectedCoefficient6
  simp only [Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  congr 1 <;> ring!
#print axioms selected6
theorem selected28 (v N Z : K) : selectedWeights v N Z 11 = literal_selectedCoefficient28 v N Z := by
  change (Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.pow (.var 2) 2))))))/(Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3)))))) (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 10))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))))) (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))))) (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))))))=_
  unfold literal_selectedCoefficient28
  simp only [Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  congr 1 <;> ring!
#print axioms selected28
theorem zero2 (v N Z : K) : zeroWeights v N Z 0 = literal_zeroCoefficient2 v N Z := by
  change (Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.pow (.var 2) 2))))/(Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.add (.mul (.int (1)) (.pow (.var 1) 2)) (.mul (.int (-1)) (.pow (.var 2) 1))))))=_
  unfold literal_zeroCoefficient2
  simp only [Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  congr 1 <;> ring!
#print axioms zero2
end
end JonesRec.Holonomic.ThirdSourceTensorResidue1Column1Bindings811
