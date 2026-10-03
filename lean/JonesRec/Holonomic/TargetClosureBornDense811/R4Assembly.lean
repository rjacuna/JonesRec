import JonesRec.Holonomic.TargetClosureBornDense811.R4Checked
import JonesRec.Holonomic.TargetClosureBornDense811.ActualGuards
import JonesRec.Holonomic.TargetClosureBornSource811
namespace JonesRec.Holonomic.TargetClosureBornDense811.R4Assembly
open Recon.RationalCircuit
open Born3SecondBinding811 TargetClosureBornSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
def coefficientExpr : Fin 55 → RExpr := ![C4_0,C4_1,C4_2,C4_3,C4_4,C4_5,C4_6,C4_7,C4_8,C4_9,C4_10,C4_11,C4_12,C4_13,C4_14,C4_15,C4_16,C4_17,C4_18,C4_19,C4_20,C4_21,C4_22,C4_23,C4_24,C4_25,C4_26,C4_27,C4_28,C4_29,C4_30,C4_31,C4_32,C4_33,C4_34,C4_35,C4_36,C4_37,C4_38,C4_39,C4_40,C4_41,C4_42,C4_43,C4_44,C4_45,C4_46,C4_47,C4_48,C4_49,C4_50,C4_51,C4_52,C4_53,C4_54]
def upperExpr : Fin 11 → RExpr := ![U4_0,U4_1,U4_2,U4_3,U4_4,U4_5,U4_6,U4_7,U4_8,U4_9,U4_10]
def coefficients (v N : K) (j : Fin 55) : K := eval ![v,N,1] (coefficientExpr j)
def upper (v N : K) (j : Fin 11) : K := eval ![v,N,1] (upperExpr j)
def phi (v N Y : K) : K := Y-v^2*N^2
def primitive (v N Y : K) : Fin 11 → K := Pi.single 4 (phi v N Y)
def shapes (v N Y : K) : Fin 5 → K := ![1,Y,1/(Y-1/(v^4*N^2)),1/(Y-1/v^2),1/(Y-1/v^2)^2]
def weight (v N Y : K) (j : Fin 11) : K := ∑ k : Fin 5, coefficients v N (finProdFinEquiv (k,j))*shapes v N Y k
theorem Strict_left_0 (v N Y : K) : eval ![v,N,Y] R4StrictC0.left=weight v N (Y) 0 := by
  simp [R4StrictC0.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_0,C4_11,C4_22,C4_33,C4_44,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_0 (v N Y : K) : eval ![v,N,Y] R4StrictC0.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R4StrictC0.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_1 (v N Y : K) : eval ![v,N,Y] R4StrictC1.left=weight v N (Y) 1 := by
  simp [R4StrictC1.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_1,C4_12,C4_23,C4_34,C4_45,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_1 (v N Y : K) : eval ![v,N,Y] R4StrictC1.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R4StrictC1.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_2 (v N Y : K) : eval ![v,N,Y] R4StrictC2.left=weight v N (Y) 2 := by
  simp [R4StrictC2.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_2,C4_13,C4_24,C4_35,C4_46,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_2 (v N Y : K) : eval ![v,N,Y] R4StrictC2.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R4StrictC2.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_3 (v N Y : K) : eval ![v,N,Y] R4StrictC3.left=weight v N (Y) 3 := by
  simp [R4StrictC3.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_3,C4_14,C4_25,C4_36,C4_47,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_3 (v N Y : K) : eval ![v,N,Y] R4StrictC3.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R4StrictC3.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_4 (v N Y : K) : eval ![v,N,Y] R4StrictC4.left=weight v N (Y) 4 := by
  simp [R4StrictC4.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_4,C4_15,C4_26,C4_37,C4_48,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_4 (v N Y : K) : eval ![v,N,Y] R4StrictC4.right=phi v N (v^2*Y)*originalValue v N Y 14-phi v N Y := by
  rw [← Original14_binding]
  simp [R4StrictC4.right,Original14,OriginalN14,OriginalD14,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_5 (v N Y : K) : eval ![v,N,Y] R4StrictC5.left=weight v N (Y) 5 := by
  simp [R4StrictC5.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_5,C4_16,C4_27,C4_38,C4_49,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_5 (v N Y : K) : eval ![v,N,Y] R4StrictC5.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R4StrictC5.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_6 (v N Y : K) : eval ![v,N,Y] R4StrictC6.left=weight v N (Y) 6 := by
  simp [R4StrictC6.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_6,C4_17,C4_28,C4_39,C4_50,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_6 (v N Y : K) : eval ![v,N,Y] R4StrictC6.right=phi v N (v^2*Y)*originalValue v N Y 15-0 := by
  rw [← Original15_binding]
  simp [R4StrictC6.right,Original15,OriginalN15,OriginalD15,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_7 (v N Y : K) : eval ![v,N,Y] R4StrictC7.left=weight v N (Y) 7 := by
  simp [R4StrictC7.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_7,C4_18,C4_29,C4_40,C4_51,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_7 (v N Y : K) : eval ![v,N,Y] R4StrictC7.right=phi v N (v^2*Y)*originalValue v N Y 16-0 := by
  rw [← Original16_binding]
  simp [R4StrictC7.right,Original16,OriginalN16,OriginalD16,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_8 (v N Y : K) : eval ![v,N,Y] R4StrictC8.left=weight v N (Y) 8 := by
  simp [R4StrictC8.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_8,C4_19,C4_30,C4_41,C4_52,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_8 (v N Y : K) : eval ![v,N,Y] R4StrictC8.right=phi v N (v^2*Y)*originalValue v N Y 0-0 := by
  rw [← Original0_binding]
  simp [R4StrictC8.right,Original0,OriginalN0,OriginalD0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_9 (v N Y : K) : eval ![v,N,Y] R4StrictC9.left=weight v N (Y) 9 := by
  simp [R4StrictC9.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_9,C4_20,C4_31,C4_42,C4_53,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_9 (v N Y : K) : eval ![v,N,Y] R4StrictC9.right=phi v N (v^2*Y)*originalValue v N Y 17-0 := by
  rw [← Original17_binding]
  simp [R4StrictC9.right,Original17,OriginalN17,OriginalD17,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_left_10 (v N Y : K) : eval ![v,N,Y] R4StrictC10.left=weight v N (Y) 10 := by
  simp [R4StrictC10.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_10,C4_21,C4_32,C4_43,C4_54,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Strict_right_10 (v N Y : K) : eval ![v,N,Y] R4StrictC10.right=phi v N (v^2*Y)*originalValue v N Y 18-0 := by
  rw [← Original18_binding]
  simp [R4StrictC10.right,Original18,OriginalN18,OriginalD18,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_0 (v N Y : K) : eval ![v,N,Y] R4TerminalC0.left=weight v N (N^2) 0 := by
  simp [R4TerminalC0.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_0,C4_11,C4_22,C4_33,C4_44,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_0 (v N Y : K) : eval ![v,N,Y] R4TerminalC0.right=upper v N 0-0 := by
  simp [R4TerminalC0.right,upper,upperExpr,U4_0,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_1 (v N Y : K) : eval ![v,N,Y] R4TerminalC1.left=weight v N (N^2) 1 := by
  simp [R4TerminalC1.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_1,C4_12,C4_23,C4_34,C4_45,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_1 (v N Y : K) : eval ![v,N,Y] R4TerminalC1.right=upper v N 1-0 := by
  simp [R4TerminalC1.right,upper,upperExpr,U4_1,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_2 (v N Y : K) : eval ![v,N,Y] R4TerminalC2.left=weight v N (N^2) 2 := by
  simp [R4TerminalC2.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_2,C4_13,C4_24,C4_35,C4_46,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_2 (v N Y : K) : eval ![v,N,Y] R4TerminalC2.right=upper v N 2-0 := by
  simp [R4TerminalC2.right,upper,upperExpr,U4_2,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_3 (v N Y : K) : eval ![v,N,Y] R4TerminalC3.left=weight v N (N^2) 3 := by
  simp [R4TerminalC3.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_3,C4_14,C4_25,C4_36,C4_47,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_3 (v N Y : K) : eval ![v,N,Y] R4TerminalC3.right=upper v N 3-0 := by
  simp [R4TerminalC3.right,upper,upperExpr,U4_3,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_4 (v N Y : K) : eval ![v,N,Y] R4TerminalC4.left=weight v N (N^2) 4 := by
  simp [R4TerminalC4.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_4,C4_15,C4_26,C4_37,C4_48,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_4 (v N Y : K) : eval ![v,N,Y] R4TerminalC4.right=upper v N 4-phi v N (N^2) := by
  simp [R4TerminalC4.right,upper,upperExpr,U4_4,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_5 (v N Y : K) : eval ![v,N,Y] R4TerminalC5.left=weight v N (N^2) 5 := by
  simp [R4TerminalC5.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_5,C4_16,C4_27,C4_38,C4_49,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_5 (v N Y : K) : eval ![v,N,Y] R4TerminalC5.right=upper v N 5-0 := by
  simp [R4TerminalC5.right,upper,upperExpr,U4_5,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_6 (v N Y : K) : eval ![v,N,Y] R4TerminalC6.left=weight v N (N^2) 6 := by
  simp [R4TerminalC6.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_6,C4_17,C4_28,C4_39,C4_50,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_6 (v N Y : K) : eval ![v,N,Y] R4TerminalC6.right=upper v N 6-0 := by
  simp [R4TerminalC6.right,upper,upperExpr,U4_6,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_7 (v N Y : K) : eval ![v,N,Y] R4TerminalC7.left=weight v N (N^2) 7 := by
  simp [R4TerminalC7.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_7,C4_18,C4_29,C4_40,C4_51,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_7 (v N Y : K) : eval ![v,N,Y] R4TerminalC7.right=upper v N 7-0 := by
  simp [R4TerminalC7.right,upper,upperExpr,U4_7,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_8 (v N Y : K) : eval ![v,N,Y] R4TerminalC8.left=weight v N (N^2) 8 := by
  simp [R4TerminalC8.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_8,C4_19,C4_30,C4_41,C4_52,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_8 (v N Y : K) : eval ![v,N,Y] R4TerminalC8.right=upper v N 8-0 := by
  simp [R4TerminalC8.right,upper,upperExpr,U4_8,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_9 (v N Y : K) : eval ![v,N,Y] R4TerminalC9.left=weight v N (N^2) 9 := by
  simp [R4TerminalC9.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_9,C4_20,C4_31,C4_42,C4_53,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_9 (v N Y : K) : eval ![v,N,Y] R4TerminalC9.right=upper v N 9-0 := by
  simp [R4TerminalC9.right,upper,upperExpr,U4_9,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_left_10 (v N Y : K) : eval ![v,N,Y] R4TerminalC10.left=weight v N (N^2) 10 := by
  simp [R4TerminalC10.left,weight,coefficients,coefficientExpr,shapes,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,C4_10,C4_21,C4_32,C4_43,C4_54,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem Terminal_right_10 (v N Y : K) : eval ![v,N,Y] R4TerminalC10.right=upper v N 10-0 := by
  simp [R4TerminalC10.right,upper,upperExpr,U4_10,phi,eval,div_eq_mul_inv]
  all_goals (ring_nf <;> simp)
theorem literal_local (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    weight v N Y=primitive v N (v^2*Y) ᵥ* originalMomentK11 v N Y-primitive v N Y := by
  classical
  rw [original_moment_matrix_binding]
  funext j
  simp only [primitive,Matrix.single_vecMul,Pi.sub_apply]
  fin_cases j
  · have hh := R4StrictC0_checked v N Y h hi
    rw [Strict_left_0,Strict_right_0] at hh
    simpa [originalK11,originalRowIds,rowIds4] using hh
  · have hh := R4StrictC1_checked v N Y h hi
    rw [Strict_left_1,Strict_right_1] at hh
    simpa [originalK11,originalRowIds,rowIds4] using hh
  · have hh := R4StrictC2_checked v N Y h hi
    rw [Strict_left_2,Strict_right_2] at hh
    simpa [originalK11,originalRowIds,rowIds4] using hh
  · have hh := R4StrictC3_checked v N Y h hi
    rw [Strict_left_3,Strict_right_3] at hh
    simpa [originalK11,originalRowIds,rowIds4] using hh
  · have hh := R4StrictC4_checked v N Y h hi
    rw [Strict_left_4,Strict_right_4] at hh
    simpa [originalK11,originalRowIds,rowIds4] using hh
  · have hh := R4StrictC5_checked v N Y h hi
    rw [Strict_left_5,Strict_right_5] at hh
    simpa [originalK11,originalRowIds,rowIds4] using hh
  · have hh := R4StrictC6_checked v N Y h hi
    rw [Strict_left_6,Strict_right_6] at hh
    simpa [originalK11,originalRowIds,rowIds4] using hh
  · have hh := R4StrictC7_checked v N Y h hi
    rw [Strict_left_7,Strict_right_7] at hh
    simpa [originalK11,originalRowIds,rowIds4] using hh
  · have hh := R4StrictC8_checked v N Y h hi
    rw [Strict_left_8,Strict_right_8] at hh
    simpa [originalK11,originalRowIds,rowIds4] using hh
  · have hh := R4StrictC9_checked v N Y h hi
    rw [Strict_left_9,Strict_right_9] at hh
    simpa [originalK11,originalRowIds,rowIds4] using hh
  · have hh := R4StrictC10_checked v N Y h hi
    rw [Strict_left_10,Strict_right_10] at hh
    simpa [originalK11,originalRowIds,rowIds4] using hh
theorem literal_terminal (v N : K) (h : BornRegular v N (N^2)) :
    weight v N (N^2)=upper v N-primitive v N (N^2) := by
  classical
  funext j
  fin_cases j
  · have hh := R4TerminalC0_checked v N (N^2) h
    rw [Terminal_left_0,Terminal_right_0] at hh
    simpa [primitive] using hh
  · have hh := R4TerminalC1_checked v N (N^2) h
    rw [Terminal_left_1,Terminal_right_1] at hh
    simpa [primitive] using hh
  · have hh := R4TerminalC2_checked v N (N^2) h
    rw [Terminal_left_2,Terminal_right_2] at hh
    simpa [primitive] using hh
  · have hh := R4TerminalC3_checked v N (N^2) h
    rw [Terminal_left_3,Terminal_right_3] at hh
    simpa [primitive] using hh
  · have hh := R4TerminalC4_checked v N (N^2) h
    rw [Terminal_left_4,Terminal_right_4] at hh
    simpa [primitive] using hh
  · have hh := R4TerminalC5_checked v N (N^2) h
    rw [Terminal_left_5,Terminal_right_5] at hh
    simpa [primitive] using hh
  · have hh := R4TerminalC6_checked v N (N^2) h
    rw [Terminal_left_6,Terminal_right_6] at hh
    simpa [primitive] using hh
  · have hh := R4TerminalC7_checked v N (N^2) h
    rw [Terminal_left_7,Terminal_right_7] at hh
    simpa [primitive] using hh
  · have hh := R4TerminalC8_checked v N (N^2) h
    rw [Terminal_left_8,Terminal_right_8] at hh
    simpa [primitive] using hh
  · have hh := R4TerminalC9_checked v N (N^2) h
    rw [Terminal_left_9,Terminal_right_9] at hh
    simpa [primitive] using hh
  · have hh := R4TerminalC10_checked v N (N^2) h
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
end JonesRec.Holonomic.TargetClosureBornDense811.R4Assembly
