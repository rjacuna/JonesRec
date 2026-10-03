import JonesRec.Holonomic.TargetClosureBornDense811.R1Checked
import JonesRec.Holonomic.TargetClosureBornDense811.ActualGuards
import JonesRec.Holonomic.TargetClosureBornSource811
namespace JonesRec.Holonomic.TargetClosureBornDense811.R1Assembly
open Recon.RationalCircuit
open Born3SecondBinding811 TargetClosureBornSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
def coefficientExpr : Fin 55 → RExpr := ![C1_0,C1_1,C1_2,C1_3,C1_4,C1_5,C1_6,C1_7,C1_8,C1_9,C1_10,C1_11,C1_12,C1_13,C1_14,C1_15,C1_16,C1_17,C1_18,C1_19,C1_20,C1_21,C1_22,C1_23,C1_24,C1_25,C1_26,C1_27,C1_28,C1_29,C1_30,C1_31,C1_32,C1_33,C1_34,C1_35,C1_36,C1_37,C1_38,C1_39,C1_40,C1_41,C1_42,C1_43,C1_44,C1_45,C1_46,C1_47,C1_48,C1_49,C1_50,C1_51,C1_52,C1_53,C1_54]
def upperExpr : Fin 11 → RExpr := ![U1_0,U1_1,U1_2,U1_3,U1_4,U1_5,U1_6,U1_7,U1_8,U1_9,U1_10]
def coefficients (v N : K) (j : Fin 55) : K := eval ![v,N,1] (coefficientExpr j)
def upper (v N : K) (j : Fin 11) : K := eval ![v,N,1] (upperExpr j)
def phi (v N Y : K) : K := Y-v^2*N^2
def primitive (v N Y : K) : Fin 11 → K := Pi.single 1 (phi v N Y)
def shapes (v N Y : K) : Fin 5 → K := ![1,Y,1/(Y-1/(v^4*N^2)),1/(Y-1/v^2),1/(Y-1/v^2)^2]
def weight (v N Y : K) (j : Fin 11) : K := ∑ k : Fin 5, coefficients v N (finProdFinEquiv (k,j))*shapes v N Y k
theorem Strict_left_0 (v N Y : K) : eval ![v,N,Y] R1StrictC0.left=weight v N (Y) 0 := by
  simp [R1StrictC0.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_0,C1_11,C1_22,C1_33,C1_44,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_0 (v N Y : K) : eval ![v,N,Y] R1StrictC0.right=phi v N (v^2*Y)*originalValue v N Y 9-0 := by
  rw [← Original9_binding]
  simp [R1StrictC0.right,Original9,OriginalN9,OriginalD9,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_1 (v N Y : K) : eval ![v,N,Y] R1StrictC1.left=weight v N (Y) 1 := by
  simp [R1StrictC1.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_1,C1_12,C1_23,C1_34,C1_45,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_1 (v N Y : K) : eval ![v,N,Y] R1StrictC1.right=phi v N (v^2*Y)*originalValue v N Y 10-phi v N Y := by
  rw [← Original10_binding]
  simp [R1StrictC1.right,Original10,OriginalN10,OriginalD10,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_2 (v N Y : K) : eval ![v,N,Y] R1StrictC2.left=weight v N (Y) 2 := by
  simp [R1StrictC2.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_2,C1_13,C1_24,C1_35,C1_46,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_2 (v N Y : K) : eval ![v,N,Y] R1StrictC2.right=phi v N (v^2*Y)*originalValue v N Y 11-0 := by
  rw [← Original11_binding]
  simp [R1StrictC2.right,Original11,OriginalN11,OriginalD11,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_3 (v N Y : K) : eval ![v,N,Y] R1StrictC3.left=weight v N (Y) 3 := by
  simp [R1StrictC3.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_3,C1_14,C1_25,C1_36,C1_47,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_3 (v N Y : K) : eval ![v,N,Y] R1StrictC3.right=phi v N (v^2*Y)*originalValue v N Y 12-0 := by
  rw [← Original12_binding]
  simp [R1StrictC3.right,Original12,OriginalN12,OriginalD12,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_4 (v N Y : K) : eval ![v,N,Y] R1StrictC4.left=weight v N (Y) 4 := by
  simp [R1StrictC4.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_4,C1_15,C1_26,C1_37,C1_48,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_4 (v N Y : K) : eval ![v,N,Y] R1StrictC4.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R1StrictC4.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_5 (v N Y : K) : eval ![v,N,Y] R1StrictC5.left=weight v N (Y) 5 := by
  simp [R1StrictC5.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_5,C1_16,C1_27,C1_38,C1_49,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_5 (v N Y : K) : eval ![v,N,Y] R1StrictC5.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R1StrictC5.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_6 (v N Y : K) : eval ![v,N,Y] R1StrictC6.left=weight v N (Y) 6 := by
  simp [R1StrictC6.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_6,C1_17,C1_28,C1_39,C1_50,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_6 (v N Y : K) : eval ![v,N,Y] R1StrictC6.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R1StrictC6.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_7 (v N Y : K) : eval ![v,N,Y] R1StrictC7.left=weight v N (Y) 7 := by
  simp [R1StrictC7.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_7,C1_18,C1_29,C1_40,C1_51,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_7 (v N Y : K) : eval ![v,N,Y] R1StrictC7.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R1StrictC7.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_8 (v N Y : K) : eval ![v,N,Y] R1StrictC8.left=weight v N (Y) 8 := by
  simp [R1StrictC8.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_8,C1_19,C1_30,C1_41,C1_52,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_8 (v N Y : K) : eval ![v,N,Y] R1StrictC8.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R1StrictC8.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_9 (v N Y : K) : eval ![v,N,Y] R1StrictC9.left=weight v N (Y) 9 := by
  simp [R1StrictC9.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_9,C1_20,C1_31,C1_42,C1_53,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_9 (v N Y : K) : eval ![v,N,Y] R1StrictC9.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R1StrictC9.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_10 (v N Y : K) : eval ![v,N,Y] R1StrictC10.left=weight v N (Y) 10 := by
  simp [R1StrictC10.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_10,C1_21,C1_32,C1_43,C1_54,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_10 (v N Y : K) : eval ![v,N,Y] R1StrictC10.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R1StrictC10.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_0 (v N Y : K) : eval ![v,N,Y] R1TerminalC0.left=weight v N (N^2) 0 := by
  simp [R1TerminalC0.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_0,C1_11,C1_22,C1_33,C1_44,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_0 (v N Y : K) : eval ![v,N,Y] R1TerminalC0.right=upper v N 0-0 := by
  simp [R1TerminalC0.right,upper,upperExpr,U1_0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_1 (v N Y : K) : eval ![v,N,Y] R1TerminalC1.left=weight v N (N^2) 1 := by
  simp [R1TerminalC1.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_1,C1_12,C1_23,C1_34,C1_45,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_1 (v N Y : K) : eval ![v,N,Y] R1TerminalC1.right=upper v N 1-phi v N (N^2) := by
  simp [R1TerminalC1.right,upper,upperExpr,U1_1,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_2 (v N Y : K) : eval ![v,N,Y] R1TerminalC2.left=weight v N (N^2) 2 := by
  simp [R1TerminalC2.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_2,C1_13,C1_24,C1_35,C1_46,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_2 (v N Y : K) : eval ![v,N,Y] R1TerminalC2.right=upper v N 2-0 := by
  simp [R1TerminalC2.right,upper,upperExpr,U1_2,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_3 (v N Y : K) : eval ![v,N,Y] R1TerminalC3.left=weight v N (N^2) 3 := by
  simp [R1TerminalC3.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_3,C1_14,C1_25,C1_36,C1_47,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_3 (v N Y : K) : eval ![v,N,Y] R1TerminalC3.right=upper v N 3-0 := by
  simp [R1TerminalC3.right,upper,upperExpr,U1_3,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_4 (v N Y : K) : eval ![v,N,Y] R1TerminalC4.left=weight v N (N^2) 4 := by
  simp [R1TerminalC4.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_4,C1_15,C1_26,C1_37,C1_48,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_4 (v N Y : K) : eval ![v,N,Y] R1TerminalC4.right=upper v N 4-0 := by
  simp [R1TerminalC4.right,upper,upperExpr,U1_4,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_5 (v N Y : K) : eval ![v,N,Y] R1TerminalC5.left=weight v N (N^2) 5 := by
  simp [R1TerminalC5.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_5,C1_16,C1_27,C1_38,C1_49,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_5 (v N Y : K) : eval ![v,N,Y] R1TerminalC5.right=upper v N 5-0 := by
  simp [R1TerminalC5.right,upper,upperExpr,U1_5,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_6 (v N Y : K) : eval ![v,N,Y] R1TerminalC6.left=weight v N (N^2) 6 := by
  simp [R1TerminalC6.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_6,C1_17,C1_28,C1_39,C1_50,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_6 (v N Y : K) : eval ![v,N,Y] R1TerminalC6.right=upper v N 6-0 := by
  simp [R1TerminalC6.right,upper,upperExpr,U1_6,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_7 (v N Y : K) : eval ![v,N,Y] R1TerminalC7.left=weight v N (N^2) 7 := by
  simp [R1TerminalC7.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_7,C1_18,C1_29,C1_40,C1_51,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_7 (v N Y : K) : eval ![v,N,Y] R1TerminalC7.right=upper v N 7-0 := by
  simp [R1TerminalC7.right,upper,upperExpr,U1_7,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_8 (v N Y : K) : eval ![v,N,Y] R1TerminalC8.left=weight v N (N^2) 8 := by
  simp [R1TerminalC8.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_8,C1_19,C1_30,C1_41,C1_52,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_8 (v N Y : K) : eval ![v,N,Y] R1TerminalC8.right=upper v N 8-0 := by
  simp [R1TerminalC8.right,upper,upperExpr,U1_8,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_9 (v N Y : K) : eval ![v,N,Y] R1TerminalC9.left=weight v N (N^2) 9 := by
  simp [R1TerminalC9.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_9,C1_20,C1_31,C1_42,C1_53,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_9 (v N Y : K) : eval ![v,N,Y] R1TerminalC9.right=upper v N 9-0 := by
  simp [R1TerminalC9.right,upper,upperExpr,U1_9,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_10 (v N Y : K) : eval ![v,N,Y] R1TerminalC10.left=weight v N (N^2) 10 := by
  simp [R1TerminalC10.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C1_10,C1_21,C1_32,C1_43,C1_54,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_10 (v N Y : K) : eval ![v,N,Y] R1TerminalC10.right=upper v N 10-0 := by
  simp [R1TerminalC10.right,upper,upperExpr,U1_10,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem literal_local (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    weight v N Y=primitive v N (v^2*Y) ᵥ* originalMomentK11 v N Y-primitive v N Y := by
  classical
  rw [original_moment_matrix_binding]
  funext j
  simp only [primitive,Matrix.single_vecMul,Pi.sub_apply]
  fin_cases j
  · have hh := R1StrictC0_checked v N Y h hi
    rw [Strict_left_0,Strict_right_0] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
  · have hh := R1StrictC1_checked v N Y h hi
    rw [Strict_left_1,Strict_right_1] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
  · have hh := R1StrictC2_checked v N Y h hi
    rw [Strict_left_2,Strict_right_2] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
  · have hh := R1StrictC3_checked v N Y h hi
    rw [Strict_left_3,Strict_right_3] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
  · have hh := R1StrictC4_checked v N Y h hi
    rw [Strict_left_4,Strict_right_4] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
  · have hh := R1StrictC5_checked v N Y h hi
    rw [Strict_left_5,Strict_right_5] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
  · have hh := R1StrictC6_checked v N Y h hi
    rw [Strict_left_6,Strict_right_6] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
  · have hh := R1StrictC7_checked v N Y h hi
    rw [Strict_left_7,Strict_right_7] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
  · have hh := R1StrictC8_checked v N Y h hi
    rw [Strict_left_8,Strict_right_8] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
  · have hh := R1StrictC9_checked v N Y h hi
    rw [Strict_left_9,Strict_right_9] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
  · have hh := R1StrictC10_checked v N Y h hi
    rw [Strict_left_10,Strict_right_10] at hh
    simpa [originalK11,originalRowIds,rowIds1] using hh
theorem literal_terminal (v N : K) (h : BornRegular v N (N^2)) :
    weight v N (N^2)=upper v N-primitive v N (N^2) := by
  classical
  funext j
  fin_cases j
  · have hh := R1TerminalC0_checked v N (N^2) h
    rw [Terminal_left_0,Terminal_right_0] at hh
    simpa [primitive] using hh
  · have hh := R1TerminalC1_checked v N (N^2) h
    rw [Terminal_left_1,Terminal_right_1] at hh
    simpa [primitive] using hh
  · have hh := R1TerminalC2_checked v N (N^2) h
    rw [Terminal_left_2,Terminal_right_2] at hh
    simpa [primitive] using hh
  · have hh := R1TerminalC3_checked v N (N^2) h
    rw [Terminal_left_3,Terminal_right_3] at hh
    simpa [primitive] using hh
  · have hh := R1TerminalC4_checked v N (N^2) h
    rw [Terminal_left_4,Terminal_right_4] at hh
    simpa [primitive] using hh
  · have hh := R1TerminalC5_checked v N (N^2) h
    rw [Terminal_left_5,Terminal_right_5] at hh
    simpa [primitive] using hh
  · have hh := R1TerminalC6_checked v N (N^2) h
    rw [Terminal_left_6,Terminal_right_6] at hh
    simpa [primitive] using hh
  · have hh := R1TerminalC7_checked v N (N^2) h
    rw [Terminal_left_7,Terminal_right_7] at hh
    simpa [primitive] using hh
  · have hh := R1TerminalC8_checked v N (N^2) h
    rw [Terminal_left_8,Terminal_right_8] at hh
    simpa [primitive] using hh
  · have hh := R1TerminalC9_checked v N (N^2) h
    rw [Terminal_left_9,Terminal_right_9] at hh
    simpa [primitive] using hh
  · have hh := R1TerminalC10_checked v N (N^2) h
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
end JonesRec.Holonomic.TargetClosureBornDense811.R1Assembly
