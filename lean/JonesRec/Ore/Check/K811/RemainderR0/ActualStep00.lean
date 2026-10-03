import JonesRec.Ore.Check.K811.RemainderR0.ActualSources00
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00
import JonesRec.Ore.Check.K811.RemainderR0.OrbitBinding
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.RemainderR0.ActualStep00
open JonesRec.Ore.Native JonesRec.Ore.Sys JonesRec.Ore.DCurv Polynomial

theorem initial_state : Matrix.Step00.prev = idP (R := ℚ) 12 := by decide +kernel

/-- The saved first matrix transition represents the actual order-twelve
coefficient companion matrix in the actual R0 quotient ring. -/
theorem actual_companion :
    toMatQ Source00.M 12 Matrix.Step00.next =
      (C0poly ActualSources00.rb 12).map
        (Ideal.Quotient.mk (Ideal.span {polyL Source00.M})) := by
  rw [← Matrix.Step00.step_matrix, toMatQ_c0Step OrbitBinding.cache_monic,
    initial_state, toMatQ_idP, one_mul]
  have h := c0Q_eq (M := Source00.M) ActualSources00.rb 12 (2 : ℚ) 0
    Matrix.Source00.cs ActualSources00.all_sources
  have hshift : (Ideal.Quotient.mk (Ideal.span {polyL Source00.M})).comp
      (shiftPow (2 : ℚ) 0) = Ideal.Quotient.mk (Ideal.span {polyL Source00.M}) :=
    RingHom.ext fun p => by simp [shiftPow]
  simpa only [hshift] using h

/-- Thus the stored first checkpoint is the actual first Phi0 matrix. -/
theorem actual_phi0_one :
    toMatQ Source00.M 12 Matrix.Step00.next =
      (Phi0 ActualSources00.rb 12 (2 : ℚ) 1).map
        (Ideal.Quotient.mk (Ideal.span {polyL Source00.M})) := by
  have hone : (1 : Matrix (Fin 12) (Fin 12) ℚ[X]).map (shiftPoly (2 : ℚ)) = 1 := by
    ext i j
    by_cases h : i = j
    · simp only [Matrix.map_apply, Matrix.one_apply, h, if_true, map_one]
    · simp only [Matrix.map_apply, Matrix.one_apply, h, if_false, map_zero]
  simpa only [Phi0, hone, mul_one] using actual_companion

/-- Every entry of actual cache row one is bound to the actual companion. -/
theorem actual_row_one (j : Fin 12) :
    phiM Source00.M ((Matrix.Step00.next.getD 1 []).getD j.val []) =
      Ideal.Quotient.mk (Ideal.span {polyL Source00.M})
        (Phi0 ActualSources00.rb 12 (2 : ℚ) 1 (1 : Fin 12) j) := by
  exact congrFun (congrFun actual_phi0_one (1 : Fin 12)) j
end JonesRec.Ore.Check.K811.RemainderR0.ActualStep00
#print axioms JonesRec.Ore.Check.K811.RemainderR0.ActualStep00.initial_state
#print axioms JonesRec.Ore.Check.K811.RemainderR0.ActualStep00.actual_companion
#print axioms JonesRec.Ore.Check.K811.RemainderR0.ActualStep00.actual_phi0_one
#print axioms JonesRec.Ore.Check.K811.RemainderR0.ActualStep00.actual_row_one
