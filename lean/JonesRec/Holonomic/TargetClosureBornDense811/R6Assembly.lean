import JonesRec.Holonomic.TargetClosureBornDense811.R6Checked
import JonesRec.Holonomic.TargetClosureBornDense811.ActualGuards
import JonesRec.Holonomic.TargetClosureBornSource811
namespace JonesRec.Holonomic.TargetClosureBornDense811.R6Assembly
open Recon.RationalCircuit
open Born3SecondBinding811 TargetClosureBornSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
def coefficientExpr : Fin 55 → RExpr := ![C6_0,C6_1,C6_2,C6_3,C6_4,C6_5,C6_6,C6_7,C6_8,C6_9,C6_10,C6_11,C6_12,C6_13,C6_14,C6_15,C6_16,C6_17,C6_18,C6_19,C6_20,C6_21,C6_22,C6_23,C6_24,C6_25,C6_26,C6_27,C6_28,C6_29,C6_30,C6_31,C6_32,C6_33,C6_34,C6_35,C6_36,C6_37,C6_38,C6_39,C6_40,C6_41,C6_42,C6_43,C6_44,C6_45,C6_46,C6_47,C6_48,C6_49,C6_50,C6_51,C6_52,C6_53,C6_54]
def upperExpr : Fin 11 → RExpr := ![U6_0,U6_1,U6_2,U6_3,U6_4,U6_5,U6_6,U6_7,U6_8,U6_9,U6_10]
def coefficients (v N : K) (j : Fin 55) : K := eval ![v,N,1] (coefficientExpr j)
def upper (v N : K) (j : Fin 11) : K := eval ![v,N,1] (upperExpr j)
def phi (v N Y : K) : K := Y-v^2*N^2
def primitive (v N Y : K) : Fin 11 → K := Pi.single 6 (phi v N Y)
def shapes (v N Y : K) : Fin 5 → K := ![1,Y,1/(Y-1/(v^4*N^2)),1/(Y-1/v^2),1/(Y-1/v^2)^2]
def weight (v N Y : K) (j : Fin 11) : K := ∑ k : Fin 5, coefficients v N (finProdFinEquiv (k,j))*shapes v N Y k
theorem Strict_left_0 (v N Y : K) : eval ![v,N,Y] R6StrictC0.left=weight v N (Y) 0 := by
  simp [R6StrictC0.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_0,C6_11,C6_22,C6_33,C6_44,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_0 (v N Y : K) : eval ![v,N,Y] R6StrictC0.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R6StrictC0.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_1 (v N Y : K) : eval ![v,N,Y] R6StrictC1.left=weight v N (Y) 1 := by
  simp [R6StrictC1.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_1,C6_12,C6_23,C6_34,C6_45,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_1 (v N Y : K) : eval ![v,N,Y] R6StrictC1.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R6StrictC1.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_2 (v N Y : K) : eval ![v,N,Y] R6StrictC2.left=weight v N (Y) 2 := by
  simp [R6StrictC2.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_2,C6_13,C6_24,C6_35,C6_46,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_2 (v N Y : K) : eval ![v,N,Y] R6StrictC2.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R6StrictC2.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_3 (v N Y : K) : eval ![v,N,Y] R6StrictC3.left=weight v N (Y) 3 := by
  simp [R6StrictC3.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_3,C6_14,C6_25,C6_36,C6_47,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_3 (v N Y : K) : eval ![v,N,Y] R6StrictC3.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R6StrictC3.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_4 (v N Y : K) : eval ![v,N,Y] R6StrictC4.left=weight v N (Y) 4 := by
  simp [R6StrictC4.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_4,C6_15,C6_26,C6_37,C6_48,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_4 (v N Y : K) : eval ![v,N,Y] R6StrictC4.right=phi v N (v^2*Y)*originalValue v N Y 9-0 := by
  rw [← Original9_binding]
  simp [R6StrictC4.right,Original9,OriginalN9,OriginalD9,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_5 (v N Y : K) : eval ![v,N,Y] R6StrictC5.left=weight v N (Y) 5 := by
  simp [R6StrictC5.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_5,C6_16,C6_27,C6_38,C6_49,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_5 (v N Y : K) : eval ![v,N,Y] R6StrictC5.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R6StrictC5.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_6 (v N Y : K) : eval ![v,N,Y] R6StrictC6.left=weight v N (Y) 6 := by
  simp [R6StrictC6.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_6,C6_17,C6_28,C6_39,C6_50,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_6 (v N Y : K) : eval ![v,N,Y] R6StrictC6.right=phi v N (v^2*Y)*originalValue v N Y 19-phi v N Y := by
  rw [← Original19_binding]
  simp [R6StrictC6.right,Original19,OriginalN19,OriginalD19,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_7 (v N Y : K) : eval ![v,N,Y] R6StrictC7.left=weight v N (Y) 7 := by
  simp [R6StrictC7.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_7,C6_18,C6_29,C6_40,C6_51,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_7 (v N Y : K) : eval ![v,N,Y] R6StrictC7.right=phi v N (v^2*Y)*originalValue v N Y 11-0 := by
  rw [← Original11_binding]
  simp [R6StrictC7.right,Original11,OriginalN11,OriginalD11,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_8 (v N Y : K) : eval ![v,N,Y] R6StrictC8.left=weight v N (Y) 8 := by
  simp [R6StrictC8.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_8,C6_19,C6_30,C6_41,C6_52,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_8 (v N Y : K) : eval ![v,N,Y] R6StrictC8.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R6StrictC8.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_9 (v N Y : K) : eval ![v,N,Y] R6StrictC9.left=weight v N (Y) 9 := by
  simp [R6StrictC9.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_9,C6_20,C6_31,C6_42,C6_53,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_9 (v N Y : K) : eval ![v,N,Y] R6StrictC9.right=phi v N (v^2*Y)*originalValue v N Y 20-0 := by
  rw [← Original20_binding]
  simp [R6StrictC9.right,Original20,OriginalN20,OriginalD20,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_10 (v N Y : K) : eval ![v,N,Y] R6StrictC10.left=weight v N (Y) 10 := by
  simp [R6StrictC10.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_10,C6_21,C6_32,C6_43,C6_54,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_10 (v N Y : K) : eval ![v,N,Y] R6StrictC10.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R6StrictC10.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_0 (v N Y : K) : eval ![v,N,Y] R6TerminalC0.left=weight v N (N^2) 0 := by
  simp [R6TerminalC0.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_0,C6_11,C6_22,C6_33,C6_44,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_0 (v N Y : K) : eval ![v,N,Y] R6TerminalC0.right=upper v N 0-0 := by
  simp [R6TerminalC0.right,upper,upperExpr,U6_0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_1 (v N Y : K) : eval ![v,N,Y] R6TerminalC1.left=weight v N (N^2) 1 := by
  simp [R6TerminalC1.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_1,C6_12,C6_23,C6_34,C6_45,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_1 (v N Y : K) : eval ![v,N,Y] R6TerminalC1.right=upper v N 1-0 := by
  simp [R6TerminalC1.right,upper,upperExpr,U6_1,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_2 (v N Y : K) : eval ![v,N,Y] R6TerminalC2.left=weight v N (N^2) 2 := by
  simp [R6TerminalC2.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_2,C6_13,C6_24,C6_35,C6_46,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_2 (v N Y : K) : eval ![v,N,Y] R6TerminalC2.right=upper v N 2-0 := by
  simp [R6TerminalC2.right,upper,upperExpr,U6_2,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_3 (v N Y : K) : eval ![v,N,Y] R6TerminalC3.left=weight v N (N^2) 3 := by
  simp [R6TerminalC3.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_3,C6_14,C6_25,C6_36,C6_47,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_3 (v N Y : K) : eval ![v,N,Y] R6TerminalC3.right=upper v N 3-0 := by
  simp [R6TerminalC3.right,upper,upperExpr,U6_3,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_4 (v N Y : K) : eval ![v,N,Y] R6TerminalC4.left=weight v N (N^2) 4 := by
  simp [R6TerminalC4.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_4,C6_15,C6_26,C6_37,C6_48,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_4 (v N Y : K) : eval ![v,N,Y] R6TerminalC4.right=upper v N 4-0 := by
  simp [R6TerminalC4.right,upper,upperExpr,U6_4,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_5 (v N Y : K) : eval ![v,N,Y] R6TerminalC5.left=weight v N (N^2) 5 := by
  simp [R6TerminalC5.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_5,C6_16,C6_27,C6_38,C6_49,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_5 (v N Y : K) : eval ![v,N,Y] R6TerminalC5.right=upper v N 5-0 := by
  simp [R6TerminalC5.right,upper,upperExpr,U6_5,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_6 (v N Y : K) : eval ![v,N,Y] R6TerminalC6.left=weight v N (N^2) 6 := by
  simp [R6TerminalC6.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_6,C6_17,C6_28,C6_39,C6_50,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_6 (v N Y : K) : eval ![v,N,Y] R6TerminalC6.right=upper v N 6-phi v N (N^2) := by
  simp [R6TerminalC6.right,upper,upperExpr,U6_6,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_7 (v N Y : K) : eval ![v,N,Y] R6TerminalC7.left=weight v N (N^2) 7 := by
  simp [R6TerminalC7.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_7,C6_18,C6_29,C6_40,C6_51,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_7 (v N Y : K) : eval ![v,N,Y] R6TerminalC7.right=upper v N 7-0 := by
  simp [R6TerminalC7.right,upper,upperExpr,U6_7,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_8 (v N Y : K) : eval ![v,N,Y] R6TerminalC8.left=weight v N (N^2) 8 := by
  simp [R6TerminalC8.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_8,C6_19,C6_30,C6_41,C6_52,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_8 (v N Y : K) : eval ![v,N,Y] R6TerminalC8.right=upper v N 8-0 := by
  simp [R6TerminalC8.right,upper,upperExpr,U6_8,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_9 (v N Y : K) : eval ![v,N,Y] R6TerminalC9.left=weight v N (N^2) 9 := by
  simp [R6TerminalC9.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_9,C6_20,C6_31,C6_42,C6_53,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_9 (v N Y : K) : eval ![v,N,Y] R6TerminalC9.right=upper v N 9-0 := by
  simp [R6TerminalC9.right,upper,upperExpr,U6_9,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_10 (v N Y : K) : eval ![v,N,Y] R6TerminalC10.left=weight v N (N^2) 10 := by
  simp [R6TerminalC10.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C6_10,C6_21,C6_32,C6_43,C6_54,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_10 (v N Y : K) : eval ![v,N,Y] R6TerminalC10.right=upper v N 10-0 := by
  simp [R6TerminalC10.right,upper,upperExpr,U6_10,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem literal_local (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    weight v N Y=primitive v N (v^2*Y) ᵥ* originalMomentK11 v N Y-primitive v N Y := by
  classical
  rw [original_moment_matrix_binding]
  funext j
  simp only [primitive,Matrix.single_vecMul,Pi.sub_apply]
  fin_cases j
  · have hh := R6StrictC0_checked v N Y h hi
    rw [Strict_left_0,Strict_right_0] at hh
    simpa [originalK11,originalRowIds,rowIds6] using hh
  · have hh := R6StrictC1_checked v N Y h hi
    rw [Strict_left_1,Strict_right_1] at hh
    simpa [originalK11,originalRowIds,rowIds6] using hh
  · have hh := R6StrictC2_checked v N Y h hi
    rw [Strict_left_2,Strict_right_2] at hh
    simpa [originalK11,originalRowIds,rowIds6] using hh
  · have hh := R6StrictC3_checked v N Y h hi
    rw [Strict_left_3,Strict_right_3] at hh
    simpa [originalK11,originalRowIds,rowIds6] using hh
  · have hh := R6StrictC4_checked v N Y h hi
    rw [Strict_left_4,Strict_right_4] at hh
    simpa [originalK11,originalRowIds,rowIds6] using hh
  · have hh := R6StrictC5_checked v N Y h hi
    rw [Strict_left_5,Strict_right_5] at hh
    simpa [originalK11,originalRowIds,rowIds6] using hh
  · have hh := R6StrictC6_checked v N Y h hi
    rw [Strict_left_6,Strict_right_6] at hh
    simpa [originalK11,originalRowIds,rowIds6] using hh
  · have hh := R6StrictC7_checked v N Y h hi
    rw [Strict_left_7,Strict_right_7] at hh
    simpa [originalK11,originalRowIds,rowIds6] using hh
  · have hh := R6StrictC8_checked v N Y h hi
    rw [Strict_left_8,Strict_right_8] at hh
    simpa [originalK11,originalRowIds,rowIds6] using hh
  · have hh := R6StrictC9_checked v N Y h hi
    rw [Strict_left_9,Strict_right_9] at hh
    simpa [originalK11,originalRowIds,rowIds6] using hh
  · have hh := R6StrictC10_checked v N Y h hi
    rw [Strict_left_10,Strict_right_10] at hh
    simpa [originalK11,originalRowIds,rowIds6] using hh
theorem literal_terminal (v N : K) (h : BornRegular v N (N^2)) :
    weight v N (N^2)=upper v N-primitive v N (N^2) := by
  classical
  funext j
  fin_cases j
  · have hh := R6TerminalC0_checked v N (N^2) h
    rw [Terminal_left_0,Terminal_right_0] at hh
    simpa [primitive] using hh
  · have hh := R6TerminalC1_checked v N (N^2) h
    rw [Terminal_left_1,Terminal_right_1] at hh
    simpa [primitive] using hh
  · have hh := R6TerminalC2_checked v N (N^2) h
    rw [Terminal_left_2,Terminal_right_2] at hh
    simpa [primitive] using hh
  · have hh := R6TerminalC3_checked v N (N^2) h
    rw [Terminal_left_3,Terminal_right_3] at hh
    simpa [primitive] using hh
  · have hh := R6TerminalC4_checked v N (N^2) h
    rw [Terminal_left_4,Terminal_right_4] at hh
    simpa [primitive] using hh
  · have hh := R6TerminalC5_checked v N (N^2) h
    rw [Terminal_left_5,Terminal_right_5] at hh
    simpa [primitive] using hh
  · have hh := R6TerminalC6_checked v N (N^2) h
    rw [Terminal_left_6,Terminal_right_6] at hh
    simpa [primitive] using hh
  · have hh := R6TerminalC7_checked v N (N^2) h
    rw [Terminal_left_7,Terminal_right_7] at hh
    simpa [primitive] using hh
  · have hh := R6TerminalC8_checked v N (N^2) h
    rw [Terminal_left_8,Terminal_right_8] at hh
    simpa [primitive] using hh
  · have hh := R6TerminalC9_checked v N (N^2) h
    rw [Terminal_left_9,Terminal_right_9] at hh
    simpa [primitive] using hh
  · have hh := R6TerminalC10_checked v N (N^2) h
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
end JonesRec.Holonomic.TargetClosureBornDense811.R6Assembly
