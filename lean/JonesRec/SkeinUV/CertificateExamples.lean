import JonesRec.SkeinUV.AnnihilationCertificate
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

/-! Small kernel-checked acceptance/rejection tests. These are algebraic fixtures,
not a claimed end-to-end knot computation. No native_decide or #eval is used. -/
namespace JonesRec.SkeinUV.AnnihilationCertificate.Examples
open JonesRec.SkeinUV.AnnihilationCertificate

def scalarMatrix : Matrix (Fin 1) (Fin 1) ℚ := fun _ _ => 2
def scalarInitial : Fin 1 → ℚ := fun _ => 1
def scalarCoefficients : Fin 3 → ℚ := fun i =>
  if i.val = 0 then 4 else if i.val = 1 then -4 else 1
def scalarWitness : Witness ℚ 1 2 := ⟨fun i _ =>
  if i.val = 0 then 1 else if i.val = 1 then 2 else 4⟩

/-- (E-2)^2 annihilates the scalar orbit 1,2,4,... . -/
theorem scalar_accepts : check (RingHom.id ℚ) scalarMatrix scalarInitial
    scalarCoefficients scalarWitness = true := by
  norm_num [check, Valid, residual, advance, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, funext_iff, scalarMatrix, scalarInitial,
    scalarCoefficients, scalarWitness]

theorem wrong_initial_rejected : check (RingHom.id ℚ) scalarMatrix (fun _ => 3)
    scalarCoefficients scalarWitness = false := by
  norm_num [check, Valid, residual, advance, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, funext_iff, scalarMatrix, scalarInitial,
    scalarCoefficients, scalarWitness]

def wrongOrbit : Witness ℚ 1 2 := ⟨fun i _ =>
  if i.val = 0 then 1 else if i.val = 1 then 3 else 4⟩
theorem wrong_orbit_rejected : check (RingHom.id ℚ) scalarMatrix scalarInitial
    scalarCoefficients wrongOrbit = false := by
  norm_num [check, Valid, residual, advance, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, funext_iff, scalarMatrix, scalarInitial,
    scalarCoefficients, scalarWitness, wrongOrbit]

def wrongCoefficients : Fin 3 → ℚ := fun i =>
  if i.val = 0 then 5 else if i.val = 1 then -4 else 1
theorem wrong_residual_rejected : check (RingHom.id ℚ) scalarMatrix scalarInitial
    wrongCoefficients scalarWitness = false := by
  norm_num [check, Valid, residual, advance, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, funext_iff, scalarMatrix, scalarInitial,
    scalarCoefficients, scalarWitness, wrongOrbit, wrongCoefficients]

theorem zero_leading_rejected : check (RingHom.id ℚ) scalarMatrix scalarInitial
    (fun _ => 0) scalarWitness = false := by
  norm_num [check, Valid, residual, advance, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, funext_iff, scalarMatrix, scalarInitial,
    scalarCoefficients, scalarWitness, wrongOrbit, wrongCoefficients]

-- A nonsymmetric matrix makes the orientation of D * v observable.
def matrix2 : Matrix (Fin 2) (Fin 2) ℚ := fun i j =>
  if i.val = 0 then (if j.val = 0 then 1 else 2)
  else (if j.val = 0 then 3 else 4)
def initial2 : Fin 2 → ℚ := fun i => if i.val = 0 then 1 else 0
def coefficients2 : Fin 3 → ℚ := fun i =>
  if i.val = 0 then -2 else if i.val = 1 then -5 else 1
def witness2 : Witness ℚ 2 2 := ⟨fun k i =>
  if k.val = 0 then initial2 i
  else if k.val = 1 then (if i.val = 0 then 1 else 3)
  else (if i.val = 0 then 7 else 15)⟩
theorem matrix_accepts : check (RingHom.id ℚ) matrix2 initial2
    coefficients2 witness2 = true := by
  norm_num [check, Valid, residual, advance, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, funext_iff, scalarMatrix, scalarInitial,
    scalarCoefficients, scalarWitness, wrongOrbit, wrongCoefficients,
    matrix2, initial2, coefficients2, witness2]

theorem transposed_matrix_rejected : check (RingHom.id ℚ) matrix2.transpose initial2
    coefficients2 witness2 = false := by
  norm_num [check, Valid, residual, advance, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, funext_iff, scalarMatrix, scalarInitial,
    scalarCoefficients, scalarWitness, wrongOrbit, wrongCoefficients,
    matrix2, initial2, coefficients2, witness2]

-- Order zero is checked rather than silently accepted as an empty loop.
theorem nonzero_order_zero_rejected : check (RingHom.id ℚ) scalarMatrix scalarInitial
    (fun _ : Fin 1 => 1) (⟨fun _ _ => 1⟩ : Witness ℚ 1 0) = false := by
  norm_num [check, Valid, residual, advance, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, funext_iff, scalarMatrix, scalarInitial,
    scalarCoefficients, scalarWitness, wrongOrbit, wrongCoefficients,
    matrix2, initial2, coefficients2, witness2]

end JonesRec.SkeinUV.AnnihilationCertificate.Examples
#print axioms JonesRec.SkeinUV.AnnihilationCertificate.Examples.scalar_accepts
#print axioms JonesRec.SkeinUV.AnnihilationCertificate.Examples.matrix_accepts
#print axioms JonesRec.SkeinUV.AnnihilationCertificate.Examples.transposed_matrix_rejected
