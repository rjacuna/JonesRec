import JonesRec.Holonomic.TerminalFirstPrimitive811
import JonesRec.Holonomic.ThirdCoupledSource811

/-! Recover the actual terminal source from the solver's retained twelve
coordinates using the independently proved original scalar constraints. -/
namespace JonesRec.Holonomic.TerminalFirstRecovery811
open TerminalFirstRecipes811 TerminalFirstState811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def keptFirst8 : Fin 6 → Fin 8 := ![1,2,4,5,6,7]

def recoverFirst8 (v N : K) (y : Fin 6 → K) : Fin 8 → K :=
  ![-originalValue v N 1 66*y 0-originalValue v N 1 66*y 2-
      originalValue v N 1 67*y 3-originalValue v N 1 68*y 5,
    y 0,y 1,-originalValue v N 1 69*y 3-originalValue v N 1 70*y 5,
    y 2,y 3,y 4,y 5]

theorem unit_value (v N X : K) : originalValue v N X 64=1 := by
  change Recon.PolynomialCircuit.eval ![v,N,X] originalNumerator64 /
    Recon.PolynomialCircuit.eval ![v,N,X] originalDenominator64=1
  simp [originalNumerator64,originalDenominator64,Recon.PolynomialCircuit.eval]

/-- General linear elimination. Its premise is instantiated below by the
independently proved finite-source theorem, not by a guessed zero relation. -/
theorem first_recovery_of_constraints (v N : K) (x : Fin 8 → K)
    (h : ∀ r : Fin 2, dotProduct (scalarConstraint2x8 v N r) x=0) :
    x=recoverFirst8 v N (fun i => x (keptFirst8 i)) := by
  have h0 : x 0+originalValue v N 1 66*x 1+originalValue v N 1 66*x 4+
      originalValue v N 1 67*x 5+originalValue v N 1 68*x 7=0 := by
    simpa [scalarConstraint2x8,scalarConstraint2x8Ids,scalarConstraint2x8Ids0,
      scalarConstraint2x8Ids1,valueOpt,dotProduct,Fin.sum_univ_succ,unit_value,
      add_assoc,add_comm,add_left_comm] using h 0
  have h1 : x 3+originalValue v N 1 69*x 5+originalValue v N 1 70*x 7=0 := by
    simpa [scalarConstraint2x8,scalarConstraint2x8Ids,scalarConstraint2x8Ids0,
      scalarConstraint2x8Ids1,valueOpt,dotProduct,Fin.sum_univ_succ,unit_value,
      add_assoc,add_comm,add_left_comm] using h 1
  funext a
  fin_cases a
  · change x 0 = -originalValue v N 1 66*x 1-originalValue v N 1 66*x 4-
      originalValue v N 1 67*x 5-originalValue v N 1 68*x 7
    linear_combination h0
  · rfl
  · rfl
  · change x 3 = -originalValue v N 1 69*x 5-originalValue v N 1 70*x 7
    linear_combination h1
  · rfl
  · rfl
  · rfl
  · rfl

theorem actual_first_recovery (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n : ℕ) :
    firstSource8 v n=recoverFirst8 v (v^n)
      (fun i => firstSource8 v n (keptFirst8 i)) := by
  exact first_recovery_of_constraints v (v^n) _
    (TerminalFirstPrimitive811.actual_first_source_constraint v hv n)

def recoveryMatrix8x6 (v N : K) : Matrix (Fin 8) (Fin 6) K :=
  ![![-originalValue v N 1 66,0,-originalValue v N 1 66,
       -originalValue v N 1 67,0,-originalValue v N 1 68],
    ![1,0,0,0,0,0],![0,1,0,0,0,0],
    ![0,0,0,-originalValue v N 1 69,0,-originalValue v N 1 70],
    ![0,0,1,0,0,0],![0,0,0,1,0,0],![0,0,0,0,1,0],![0,0,0,0,0,1]]

theorem recover_first_matrix (v N : K) (y : Fin 6 → K) :
    (recoveryMatrix8x6 v N).mulVec y=recoverFirst8 v N y := by
  funext a
  fin_cases a <;> simp [recoveryMatrix8x6,recoverFirst8,Matrix.mulVec,
    dotProduct,Fin.sum_univ_succ] <;> ring

/-- The retained twelve rows are precisely the six nonpivot first-state
coordinates paired with the two closed tail coordinates. This is a literal
source-index binding and requires no recurrence or nonzero hypothesis. -/
theorem retained_terminal_coordinate (v : K) (n k3 : ℕ) (a : Fin 6) (d : Fin 2) :
    ThirdCoupledSource811.actualTerminalFamily12 v n k3 (finProdFinEquiv (a,d))=
      SecondSourceTerminalSource811.serializedTerminalSource16 v n k3
        (finProdFinEquiv (keptFirst8 a,d)) := by
  fin_cases a <;> fin_cases d <;> rfl

def recoverTerminal16 (v N : K) (y : Fin 12 → K) (j : Fin 16) : K :=
  let ad : Fin 8 × Fin 2 := finProdFinEquiv.symm j
  recoverFirst8 v N (fun i => y (finProdFinEquiv (i,ad.2))) ad.1

theorem recover_first_smul (v N s : K) (y : Fin 6 → K) :
    recoverFirst8 v N (fun i => s*y i)=fun a => s*recoverFirst8 v N y a := by
  funext a
  fin_cases a <;> simp [recoverFirst8] <;> ring

/-- Unconditional source recovery on the actual finite sums: the four
omitted terminal coordinates are consequences of the independently proved
original scalar constraints, including their true joint-top child. -/
theorem actual_terminal_recovery (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k3 : ℕ) :
    SecondSourceTerminalSource811.serializedTerminalSource16 v n k3=
      recoverTerminal16 v (v^n) (ThirdCoupledSource811.actualTerminalFamily12 v n k3) := by
  funext j
  let ad : Fin 8 × Fin 2 := finProdFinEquiv.symm j
  rw [actual_serialized_terminal_source16]
  change outside v n k3 ad.2*firstSource8 v n ad.1=
    recoverFirst8 v (v^n)
      (fun i => ThirdCoupledSource811.actualTerminalFamily12 v n k3
        (finProdFinEquiv (i,ad.2))) ad.1
  have hret : (fun i : Fin 6 => ThirdCoupledSource811.actualTerminalFamily12 v n k3
      (finProdFinEquiv (i,ad.2)))=
      (fun i => outside v n k3 ad.2*firstSource8 v n (keptFirst8 i)) := by
    funext i
    rw [retained_terminal_coordinate,actual_serialized_terminal_source16]
    simp only [Equiv.symm_apply_apply]
  rw [hret,recover_first_smul]
  exact congrArg (fun x : Fin 8 → K => outside v n k3 ad.2*x ad.1)
    (actual_first_recovery v hv n)

def recoveryMatrix16x12 (v N : K) : Matrix (Fin 16) (Fin 12) K := fun j r =>
  let ad : Fin 8 × Fin 2 := finProdFinEquiv.symm j
  let it : Fin 6 × Fin 2 := finProdFinEquiv.symm r
  recoveryMatrix8x6 v N ad.1 it.1*(if ad.2=it.2 then 1 else 0)

theorem recover_terminal_matrix (v N : K) (y : Fin 12 → K) :
    (recoveryMatrix16x12 v N).mulVec y=recoverTerminal16 v N y := by
  funext j
  change (∑ r : Fin 12, recoveryMatrix16x12 v N j r*y r)=_
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 6 × Fin 2 ≃ Fin 12)]
  simp only [recoveryMatrix16x12,Equiv.symm_apply_apply,Fintype.sum_prod_type]
  simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  exact congrFun (recover_first_matrix v N
    (fun i => y (finProdFinEquiv (i,((finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).symm j).2))))
      ((finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).symm j).1

theorem actual_terminal_matrix_recovery (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k3 : ℕ) :
    SecondSourceTerminalSource811.serializedTerminalSource16 v n k3=
      (recoveryMatrix16x12 v (v^n)).mulVec
        (ThirdCoupledSource811.actualTerminalFamily12 v n k3) := by
  rw [recover_terminal_matrix]
  exact actual_terminal_recovery v hv n k3

/-- Reconstruct the complete genuine44-coordinate terminal face in every
finite third-axis box. This uses the already proved physical tail reduction. -/
theorem actual_full_terminal_recovery (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk : k3≤n) :
    ThirdEndpointSource811.serializedSource44 v n n k3=
      (SecondSourceTerminalSource811.serializedTerminalMatrix v (v^n) ((v^k3)^2)*
        recoveryMatrix16x12 v (v^n)).mulVec
          (ThirdCoupledSource811.actualTerminalFamily12 v n k3) := by
  rw [SecondSourceTerminalSource811.actual_serialized_terminal v n k3 hk,
    actual_terminal_matrix_recovery v hv n k3,Matrix.mulVec_mulVec]

#print axioms unit_value
#print axioms first_recovery_of_constraints
#print axioms actual_first_recovery
#print axioms retained_terminal_coordinate
#print axioms recover_first_smul
#print axioms actual_terminal_recovery
#print axioms recover_first_matrix
#print axioms recover_terminal_matrix
#print axioms actual_terminal_matrix_recovery
#print axioms actual_full_terminal_recovery
end
end JonesRec.Holonomic.TerminalFirstRecovery811
