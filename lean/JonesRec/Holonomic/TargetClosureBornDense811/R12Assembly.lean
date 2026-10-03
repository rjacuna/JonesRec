import JonesRec.Holonomic.TargetClosureBornDense811.R12Checked
import JonesRec.Holonomic.TargetClosureBornDense811.ActualGuards
import JonesRec.Holonomic.TargetClosureBornSource811
namespace JonesRec.Holonomic.TargetClosureBornDense811.R12Assembly
open Recon.RationalCircuit
open Born3SecondBinding811 TargetClosureBornSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
def coefficientExpr : Fin 55 → RExpr := ![C12_0,C12_1,C12_2,C12_3,C12_4,C12_5,C12_6,C12_7,C12_8,C12_9,C12_10,C12_11,C12_12,C12_13,C12_14,C12_15,C12_16,C12_17,C12_18,C12_19,C12_20,C12_21,C12_22,C12_23,C12_24,C12_25,C12_26,C12_27,C12_28,C12_29,C12_30,C12_31,C12_32,C12_33,C12_34,C12_35,C12_36,C12_37,C12_38,C12_39,C12_40,C12_41,C12_42,C12_43,C12_44,C12_45,C12_46,C12_47,C12_48,C12_49,C12_50,C12_51,C12_52,C12_53,C12_54]
def upperExpr : Fin 11 → RExpr := ![U12_0,U12_1,U12_2,U12_3,U12_4,U12_5,U12_6,U12_7,U12_8,U12_9,U12_10]
def coefficients (v N : K) (j : Fin 55) : K := eval ![v,N,1] (coefficientExpr j)
def upper (v N : K) (j : Fin 11) : K := eval ![v,N,1] (upperExpr j)
def phi (v N Y : K) : K := 1/Y-1/(v^2*N^2)
def primitive (v N Y : K) : Fin 11 → K := Pi.single 1 (phi v N Y)
def shapes (v N Y : K) : Fin 5 → K := ![1,Y,1/(Y-1/(v^4*N^2)),1/(Y-1/v^2),1/(Y-1/v^2)^2]
def weight (v N Y : K) (j : Fin 11) : K := ∑ k : Fin 5, coefficients v N (finProdFinEquiv (k,j))*shapes v N Y k
theorem Strict_left_0 (v N Y : K) : eval ![v,N,Y] R12StrictC0.left=weight v N (Y) 0 := by
  simp [R12StrictC0.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_0,C12_11,C12_22,C12_33,C12_44,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_0 (v N Y : K) : eval ![v,N,Y] R12StrictC0.right=phi v N (v^2*Y)*originalValue v N Y 9-0 := by
  rw [← Original9_binding]
  simp [R12StrictC0.right,Original9,OriginalN9,OriginalD9,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_1 (v N Y : K) : eval ![v,N,Y] R12StrictC1.left=weight v N (Y) 1 := by
  simp [R12StrictC1.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_1,C12_12,C12_23,C12_34,C12_45,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_1 (v N Y : K) : eval ![v,N,Y] R12StrictC1.right=phi v N (v^2*Y)*originalValue v N Y 10-phi v N Y := by
  rw [← Original10_binding]
  simp [R12StrictC1.right,Original10,OriginalN10,OriginalD10,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_2 (v N Y : K) : eval ![v,N,Y] R12StrictC2.left=weight v N (Y) 2 := by
  simp [R12StrictC2.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_2,C12_13,C12_24,C12_35,C12_46,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_2 (v N Y : K) : eval ![v,N,Y] R12StrictC2.right=phi v N (v^2*Y)*originalValue v N Y 11-0 := by
  rw [← Original11_binding]
  simp [R12StrictC2.right,Original11,OriginalN11,OriginalD11,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_3 (v N Y : K) : eval ![v,N,Y] R12StrictC3.left=weight v N (Y) 3 := by
  simp [R12StrictC3.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_3,C12_14,C12_25,C12_36,C12_47,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_3 (v N Y : K) : eval ![v,N,Y] R12StrictC3.right=phi v N (v^2*Y)*originalValue v N Y 12-0 := by
  rw [← Original12_binding]
  simp [R12StrictC3.right,Original12,OriginalN12,OriginalD12,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_4 (v N Y : K) : eval ![v,N,Y] R12StrictC4.left=weight v N (Y) 4 := by
  simp [R12StrictC4.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_4,C12_15,C12_26,C12_37,C12_48,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_4 (v N Y : K) : eval ![v,N,Y] R12StrictC4.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R12StrictC4.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_5 (v N Y : K) : eval ![v,N,Y] R12StrictC5.left=weight v N (Y) 5 := by
  simp [R12StrictC5.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_5,C12_16,C12_27,C12_38,C12_49,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_5 (v N Y : K) : eval ![v,N,Y] R12StrictC5.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R12StrictC5.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_6 (v N Y : K) : eval ![v,N,Y] R12StrictC6.left=weight v N (Y) 6 := by
  simp [R12StrictC6.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_6,C12_17,C12_28,C12_39,C12_50,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_6 (v N Y : K) : eval ![v,N,Y] R12StrictC6.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R12StrictC6.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_7 (v N Y : K) : eval ![v,N,Y] R12StrictC7.left=weight v N (Y) 7 := by
  simp [R12StrictC7.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_7,C12_18,C12_29,C12_40,C12_51,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_7 (v N Y : K) : eval ![v,N,Y] R12StrictC7.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R12StrictC7.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_8 (v N Y : K) : eval ![v,N,Y] R12StrictC8.left=weight v N (Y) 8 := by
  simp [R12StrictC8.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_8,C12_19,C12_30,C12_41,C12_52,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_8 (v N Y : K) : eval ![v,N,Y] R12StrictC8.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R12StrictC8.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_9 (v N Y : K) : eval ![v,N,Y] R12StrictC9.left=weight v N (Y) 9 := by
  simp [R12StrictC9.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_9,C12_20,C12_31,C12_42,C12_53,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_9 (v N Y : K) : eval ![v,N,Y] R12StrictC9.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R12StrictC9.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_10 (v N Y : K) : eval ![v,N,Y] R12StrictC10.left=weight v N (Y) 10 := by
  simp [R12StrictC10.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_10,C12_21,C12_32,C12_43,C12_54,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_10 (v N Y : K) : eval ![v,N,Y] R12StrictC10.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R12StrictC10.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_0 (v N Y : K) : eval ![v,N,Y] R12TerminalC0.left=weight v N (N^2) 0 := by
  simp [R12TerminalC0.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_0,C12_11,C12_22,C12_33,C12_44,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_0 (v N Y : K) : eval ![v,N,Y] R12TerminalC0.right=upper v N 0-0 := by
  simp [R12TerminalC0.right,upper,upperExpr,U12_0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_1 (v N Y : K) : eval ![v,N,Y] R12TerminalC1.left=weight v N (N^2) 1 := by
  simp [R12TerminalC1.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_1,C12_12,C12_23,C12_34,C12_45,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_1 (v N Y : K) : eval ![v,N,Y] R12TerminalC1.right=upper v N 1-phi v N (N^2) := by
  simp [R12TerminalC1.right,upper,upperExpr,U12_1,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_2 (v N Y : K) : eval ![v,N,Y] R12TerminalC2.left=weight v N (N^2) 2 := by
  simp [R12TerminalC2.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_2,C12_13,C12_24,C12_35,C12_46,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_2 (v N Y : K) : eval ![v,N,Y] R12TerminalC2.right=upper v N 2-0 := by
  simp [R12TerminalC2.right,upper,upperExpr,U12_2,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_3 (v N Y : K) : eval ![v,N,Y] R12TerminalC3.left=weight v N (N^2) 3 := by
  simp [R12TerminalC3.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_3,C12_14,C12_25,C12_36,C12_47,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_3 (v N Y : K) : eval ![v,N,Y] R12TerminalC3.right=upper v N 3-0 := by
  simp [R12TerminalC3.right,upper,upperExpr,U12_3,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_4 (v N Y : K) : eval ![v,N,Y] R12TerminalC4.left=weight v N (N^2) 4 := by
  simp [R12TerminalC4.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_4,C12_15,C12_26,C12_37,C12_48,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_4 (v N Y : K) : eval ![v,N,Y] R12TerminalC4.right=upper v N 4-0 := by
  simp [R12TerminalC4.right,upper,upperExpr,U12_4,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_5 (v N Y : K) : eval ![v,N,Y] R12TerminalC5.left=weight v N (N^2) 5 := by
  simp [R12TerminalC5.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_5,C12_16,C12_27,C12_38,C12_49,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_5 (v N Y : K) : eval ![v,N,Y] R12TerminalC5.right=upper v N 5-0 := by
  simp [R12TerminalC5.right,upper,upperExpr,U12_5,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_6 (v N Y : K) : eval ![v,N,Y] R12TerminalC6.left=weight v N (N^2) 6 := by
  simp [R12TerminalC6.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_6,C12_17,C12_28,C12_39,C12_50,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_6 (v N Y : K) : eval ![v,N,Y] R12TerminalC6.right=upper v N 6-0 := by
  simp [R12TerminalC6.right,upper,upperExpr,U12_6,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_7 (v N Y : K) : eval ![v,N,Y] R12TerminalC7.left=weight v N (N^2) 7 := by
  simp [R12TerminalC7.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_7,C12_18,C12_29,C12_40,C12_51,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_7 (v N Y : K) : eval ![v,N,Y] R12TerminalC7.right=upper v N 7-0 := by
  simp [R12TerminalC7.right,upper,upperExpr,U12_7,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_8 (v N Y : K) : eval ![v,N,Y] R12TerminalC8.left=weight v N (N^2) 8 := by
  simp [R12TerminalC8.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_8,C12_19,C12_30,C12_41,C12_52,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_8 (v N Y : K) : eval ![v,N,Y] R12TerminalC8.right=upper v N 8-0 := by
  simp [R12TerminalC8.right,upper,upperExpr,U12_8,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_9 (v N Y : K) : eval ![v,N,Y] R12TerminalC9.left=weight v N (N^2) 9 := by
  simp [R12TerminalC9.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_9,C12_20,C12_31,C12_42,C12_53,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_9 (v N Y : K) : eval ![v,N,Y] R12TerminalC9.right=upper v N 9-0 := by
  simp [R12TerminalC9.right,upper,upperExpr,U12_9,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_10 (v N Y : K) : eval ![v,N,Y] R12TerminalC10.left=weight v N (N^2) 10 := by
  simp [R12TerminalC10.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C12_10,C12_21,C12_32,C12_43,C12_54,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_10 (v N Y : K) : eval ![v,N,Y] R12TerminalC10.right=upper v N 10-0 := by
  simp [R12TerminalC10.right,upper,upperExpr,U12_10,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem literal_local (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    weight v N Y=primitive v N (v^2*Y) ᵥ* originalMomentK11 v N Y-primitive v N Y := by
  classical
  rw [original_moment_matrix_binding]
  funext j
  simp only [primitive,Matrix.single_vecMul,Pi.sub_apply]
  fin_cases j
  · have hh := R12StrictC0_checked v N Y h hi
    rw [Strict_left_0,Strict_right_0] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
  · have hh := R12StrictC1_checked v N Y h hi
    rw [Strict_left_1,Strict_right_1] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
  · have hh := R12StrictC2_checked v N Y h hi
    rw [Strict_left_2,Strict_right_2] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
  · have hh := R12StrictC3_checked v N Y h hi
    rw [Strict_left_3,Strict_right_3] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
  · have hh := R12StrictC4_checked v N Y h hi
    rw [Strict_left_4,Strict_right_4] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
  · have hh := R12StrictC5_checked v N Y h hi
    rw [Strict_left_5,Strict_right_5] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
  · have hh := R12StrictC6_checked v N Y h hi
    rw [Strict_left_6,Strict_right_6] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
  · have hh := R12StrictC7_checked v N Y h hi
    rw [Strict_left_7,Strict_right_7] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
  · have hh := R12StrictC8_checked v N Y h hi
    rw [Strict_left_8,Strict_right_8] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
  · have hh := R12StrictC9_checked v N Y h hi
    rw [Strict_left_9,Strict_right_9] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
  · have hh := R12StrictC10_checked v N Y h hi
    rw [Strict_left_10,Strict_right_10] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
theorem literal_terminal (v N : K) (h : BornRegular v N (N^2)) :
    weight v N (N^2)=upper v N-primitive v N (N^2) := by
  classical
  funext j
  fin_cases j
  · have hh := R12TerminalC0_checked v N (N^2) h
    rw [Terminal_left_0,Terminal_right_0] at hh
    simpa [primitive] using hh
  · have hh := R12TerminalC1_checked v N (N^2) h
    rw [Terminal_left_1,Terminal_right_1] at hh
    simpa [primitive] using hh
  · have hh := R12TerminalC2_checked v N (N^2) h
    rw [Terminal_left_2,Terminal_right_2] at hh
    simpa [primitive] using hh
  · have hh := R12TerminalC3_checked v N (N^2) h
    rw [Terminal_left_3,Terminal_right_3] at hh
    simpa [primitive] using hh
  · have hh := R12TerminalC4_checked v N (N^2) h
    rw [Terminal_left_4,Terminal_right_4] at hh
    simpa [primitive] using hh
  · have hh := R12TerminalC5_checked v N (N^2) h
    rw [Terminal_left_5,Terminal_right_5] at hh
    simpa [primitive] using hh
  · have hh := R12TerminalC6_checked v N (N^2) h
    rw [Terminal_left_6,Terminal_right_6] at hh
    simpa [primitive] using hh
  · have hh := R12TerminalC7_checked v N (N^2) h
    rw [Terminal_left_7,Terminal_right_7] at hh
    simpa [primitive] using hh
  · have hh := R12TerminalC8_checked v N (N^2) h
    rw [Terminal_left_8,Terminal_right_8] at hh
    simpa [primitive] using hh
  · have hh := R12TerminalC9_checked v N (N^2) h
    rw [Terminal_left_9,Terminal_right_9] at hh
    simpa [primitive] using hh
  · have hh := R12TerminalC10_checked v N (N^2) h
    rw [Terminal_left_10,Terminal_right_10] at hh
    simpa [primitive] using hh
theorem actual_weight (n k : ℕ) :
    momentWeight n k (coefficients ActualMomentSource811.v (ActualMomentSource811.v^n)) =
      weight ActualMomentSource811.v (ActualMomentSource811.v^n) ((ActualMomentSource811.v^k)^2) := by
  funext j
  rfl
theorem actual_serialized_row (frame future : ActualMomentSource811.Profile) (n : ℕ) :
    dotProduct (sourceRow (coefficients ActualMomentSource811.v (ActualMomentSource811.v^n))
      (primitive ActualMomentSource811.v (ActualMomentSource811.v^n) 1)
      (upper ActualMomentSource811.v (ActualMomentSource811.v^n)))
      (ActualMomentSource811.source1319 frame future n)=0 := by
  let v := ActualMomentSource811.v
  have hl (k : ℕ) (hk : k<n) : momentWeight n k (coefficients v (v^n)) =
      primitive v (v^n) ((v^(k+1))^2) ᵥ* originalMomentK11 v (v^n) ((v^k)^2)-primitive v (v^n) ((v^k)^2) := by
    rw [actual_weight]
    have he : (v^(k+1))^2=v^2*(v^k)^2 := by rw [pow_succ]; ring
    rw [he]
    exact literal_local v (v^n) ((v^k)^2) (actual_born_regular n k) (actual_born_interior n k hk)
  have ht : momentWeight n n (coefficients v (v^n))=upper v (v^n)-primitive v (v^n) ((v^n)^2) := by
    rw [actual_weight]
    exact literal_terminal v (v^n) (actual_born_regular n n)
  have hh := actual_serialized_primitive frame future n (coefficients v (v^n))
    (fun k => primitive v (v^n) ((v^k)^2)) (upper v (v^n)) hl ht
  simpa only [pow_zero,one_pow] using hh
#print axioms literal_local
#print axioms literal_terminal
#print axioms actual_serialized_row
end
end JonesRec.Holonomic.TargetClosureBornDense811.R12Assembly
