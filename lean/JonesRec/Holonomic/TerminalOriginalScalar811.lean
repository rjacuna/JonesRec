import JonesRec.Holonomic.TerminalOriginalScalar811.F0
import JonesRec.Holonomic.TerminalOriginalScalar811.F1
import JonesRec.Holonomic.TerminalOriginalScalar811.F2
import JonesRec.Holonomic.TerminalOriginalScalar811.F3
import JonesRec.Holonomic.TerminalOriginalScalar811.F4
import JonesRec.Holonomic.TerminalOriginalScalar811.F5
import JonesRec.Holonomic.TerminalOriginalScalar811.F6
import JonesRec.Holonomic.TerminalOriginalScalar811.F7
import JonesRec.Holonomic.TerminalOriginalScalar811.F8
import JonesRec.Holonomic.TerminalOriginalScalar811.F9
import JonesRec.Holonomic.TerminalOriginalScalar811.F10
import JonesRec.Holonomic.TerminalOriginalScalar811.F11
import JonesRec.Holonomic.TerminalOriginalScalar811.F12
import JonesRec.Holonomic.TerminalOriginalScalar811.F13
import JonesRec.Holonomic.TerminalOriginalScalar811.F14
import JonesRec.Holonomic.TerminalOriginalScalar811.F15
import JonesRec.Holonomic.TerminalOriginalScalar811.F16
import JonesRec.Holonomic.TerminalOriginalScalar811.F17
import JonesRec.Holonomic.TerminalOriginalScalar811.Point

namespace JonesRec.Holonomic.TerminalOriginalScalar811
open Data
open TerminalFirstRecipes811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
theorem original_scalar_binding (v N : K) (h : Regular v N 1) :
    targetMatrix v N=pointMatrix v N*TerminalFirstRecovery811.recoveryMatrix8x6 v N := by
  funext r c
  fin_cases r
  · fin_cases c
    · simpa [targetMatrix,targetIds,targetIds0,targetOpt,targetValue,pointMatrix,pointIds,pointIds0,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F0.fraction_binding v N h).symm
    · simp [targetMatrix,targetIds,targetIds0,targetOpt,targetValue,pointMatrix,pointIds,pointIds0,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simpa [targetMatrix,targetIds,targetIds0,targetOpt,targetValue,pointMatrix,pointIds,pointIds0,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F0.fraction_binding v N h).symm
    · simpa [targetMatrix,targetIds,targetIds0,targetOpt,targetValue,pointMatrix,pointIds,pointIds0,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F1.fraction_binding v N h).symm
    · simp [targetMatrix,targetIds,targetIds0,targetOpt,targetValue,pointMatrix,pointIds,pointIds0,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simpa [targetMatrix,targetIds,targetIds0,targetOpt,targetValue,pointMatrix,pointIds,pointIds0,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F2.fraction_binding v N h).symm
  · fin_cases c
    · simpa [targetMatrix,targetIds,targetIds1,targetOpt,targetValue,pointMatrix,pointIds,pointIds1,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F3.fraction_binding v N h).symm
    · simp [targetMatrix,targetIds,targetIds1,targetOpt,targetValue,pointMatrix,pointIds,pointIds1,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds1,targetOpt,targetValue,pointMatrix,pointIds,pointIds1,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds1,targetOpt,targetValue,pointMatrix,pointIds,pointIds1,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds1,targetOpt,targetValue,pointMatrix,pointIds,pointIds1,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds1,targetOpt,targetValue,pointMatrix,pointIds,pointIds1,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
  · fin_cases c
    · simp [targetMatrix,targetIds,targetIds2,targetOpt,targetValue,pointMatrix,pointIds,pointIds2,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simpa [targetMatrix,targetIds,targetIds2,targetOpt,targetValue,pointMatrix,pointIds,pointIds2,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F3.fraction_binding v N h).symm
    · simp [targetMatrix,targetIds,targetIds2,targetOpt,targetValue,pointMatrix,pointIds,pointIds2,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds2,targetOpt,targetValue,pointMatrix,pointIds,pointIds2,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds2,targetOpt,targetValue,pointMatrix,pointIds,pointIds2,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds2,targetOpt,targetValue,pointMatrix,pointIds,pointIds2,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
  · fin_cases c
    · simpa [targetMatrix,targetIds,targetIds3,targetOpt,targetValue,pointMatrix,pointIds,pointIds3,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F4.fraction_binding v N h).symm
    · simpa [targetMatrix,targetIds,targetIds3,targetOpt,targetValue,pointMatrix,pointIds,pointIds3,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F5.fraction_binding v N h).symm
    · simpa [targetMatrix,targetIds,targetIds3,targetOpt,targetValue,pointMatrix,pointIds,pointIds3,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F6.fraction_binding v N h).symm
    · simpa [targetMatrix,targetIds,targetIds3,targetOpt,targetValue,pointMatrix,pointIds,pointIds3,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F7.fraction_binding v N h).symm
    · simp [targetMatrix,targetIds,targetIds3,targetOpt,targetValue,pointMatrix,pointIds,pointIds3,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simpa [targetMatrix,targetIds,targetIds3,targetOpt,targetValue,pointMatrix,pointIds,pointIds3,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F8.fraction_binding v N h).symm
  · fin_cases c
    · simp [targetMatrix,targetIds,targetIds4,targetOpt,targetValue,pointMatrix,pointIds,pointIds4,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds4,targetOpt,targetValue,pointMatrix,pointIds,pointIds4,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds4,targetOpt,targetValue,pointMatrix,pointIds,pointIds4,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simpa [targetMatrix,targetIds,targetIds4,targetOpt,targetValue,pointMatrix,pointIds,pointIds4,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F9.fraction_binding v N h).symm
    · simp [targetMatrix,targetIds,targetIds4,targetOpt,targetValue,pointMatrix,pointIds,pointIds4,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simpa [targetMatrix,targetIds,targetIds4,targetOpt,targetValue,pointMatrix,pointIds,pointIds4,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F10.fraction_binding v N h).symm
  · fin_cases c
    · simp [targetMatrix,targetIds,targetIds5,targetOpt,targetValue,pointMatrix,pointIds,pointIds5,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds5,targetOpt,targetValue,pointMatrix,pointIds,pointIds5,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simpa [targetMatrix,targetIds,targetIds5,targetOpt,targetValue,pointMatrix,pointIds,pointIds5,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F3.fraction_binding v N h).symm
    · simp [targetMatrix,targetIds,targetIds5,targetOpt,targetValue,pointMatrix,pointIds,pointIds5,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds5,targetOpt,targetValue,pointMatrix,pointIds,pointIds5,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds5,targetOpt,targetValue,pointMatrix,pointIds,pointIds5,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
  · fin_cases c
    · simp [targetMatrix,targetIds,targetIds6,targetOpt,targetValue,pointMatrix,pointIds,pointIds6,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds6,targetOpt,targetValue,pointMatrix,pointIds,pointIds6,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds6,targetOpt,targetValue,pointMatrix,pointIds,pointIds6,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simpa [targetMatrix,targetIds,targetIds6,targetOpt,targetValue,pointMatrix,pointIds,pointIds6,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F3.fraction_binding v N h).symm
    · simp [targetMatrix,targetIds,targetIds6,targetOpt,targetValue,pointMatrix,pointIds,pointIds6,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds6,targetOpt,targetValue,pointMatrix,pointIds,pointIds6,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
  · fin_cases c
    · simp [targetMatrix,targetIds,targetIds7,targetOpt,targetValue,pointMatrix,pointIds,pointIds7,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds7,targetOpt,targetValue,pointMatrix,pointIds,pointIds7,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds7,targetOpt,targetValue,pointMatrix,pointIds,pointIds7,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds7,targetOpt,targetValue,pointMatrix,pointIds,pointIds7,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simpa [targetMatrix,targetIds,targetIds7,targetOpt,targetValue,pointMatrix,pointIds,pointIds7,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F3.fraction_binding v N h).symm
    · simp [targetMatrix,targetIds,targetIds7,targetOpt,targetValue,pointMatrix,pointIds,pointIds7,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
  · fin_cases c
    · simp [targetMatrix,targetIds,targetIds8,targetOpt,targetValue,pointMatrix,pointIds,pointIds8,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds8,targetOpt,targetValue,pointMatrix,pointIds,pointIds8,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simpa [targetMatrix,targetIds,targetIds8,targetOpt,targetValue,pointMatrix,pointIds,pointIds8,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F11.fraction_binding v N h).symm
    · simpa [targetMatrix,targetIds,targetIds8,targetOpt,targetValue,pointMatrix,pointIds,pointIds8,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F12.fraction_binding v N h).symm
    · simpa [targetMatrix,targetIds,targetIds8,targetOpt,targetValue,pointMatrix,pointIds,pointIds8,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F13.fraction_binding v N h).symm
    · simpa [targetMatrix,targetIds,targetIds8,targetOpt,targetValue,pointMatrix,pointIds,pointIds8,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F14.fraction_binding v N h).symm
  · fin_cases c
    · simp [targetMatrix,targetIds,targetIds9,targetOpt,targetValue,pointMatrix,pointIds,pointIds9,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds9,targetOpt,targetValue,pointMatrix,pointIds,pointIds9,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds9,targetOpt,targetValue,pointMatrix,pointIds,pointIds9,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simpa [targetMatrix,targetIds,targetIds9,targetOpt,targetValue,pointMatrix,pointIds,pointIds9,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F15.fraction_binding v N h).symm
    · simpa [targetMatrix,targetIds,targetIds9,targetOpt,targetValue,pointMatrix,pointIds,pointIds9,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F16.fraction_binding v N h).symm
    · simpa [targetMatrix,targetIds,targetIds9,targetOpt,targetValue,pointMatrix,pointIds,pointIds9,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F17.fraction_binding v N h).symm
  · fin_cases c
    · simp [targetMatrix,targetIds,targetIds10,targetOpt,targetValue,pointMatrix,pointIds,pointIds10,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds10,targetOpt,targetValue,pointMatrix,pointIds,pointIds10,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds10,targetOpt,targetValue,pointMatrix,pointIds,pointIds10,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds10,targetOpt,targetValue,pointMatrix,pointIds,pointIds10,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simp [targetMatrix,targetIds,targetIds10,targetOpt,targetValue,pointMatrix,pointIds,pointIds10,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value]
    · simpa [targetMatrix,targetIds,targetIds10,targetOpt,targetValue,pointMatrix,pointIds,pointIds10,pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value] using (F3.fraction_binding v N h).symm
theorem canonical_scalar_binding (v N : K) (h : Regular v N 1) :
    targetMatrix v N=SecondSourceTerminalSource811.terminalIncidentMatrix v N*
      TerminalFirstRecovery811.recoveryMatrix8x6 v N := by
  rw [original_scalar_binding v N h,Point.matrix_binding v N h]
#print axioms original_scalar_binding
#print axioms canonical_scalar_binding
end
end JonesRec.Holonomic.TerminalOriginalScalar811
