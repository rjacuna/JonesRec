import JonesRec.Holonomic.TargetClosureKernelGuards811
import JonesRec.Recon.PackedModularCircuit
/-! Exact factors of the242-row source coefficient bank. Primitive and
source semantics are separate obligations. Inventory SHA256: c43ff2f2378d858d641d6c7581b9a7d6f78fba20f3a12e54a5aaf097d40482f8 -/
namespace JonesRec.Holonomic.TargetClosureSourceDenominators811
open Recon.PolynomialCircuit TargetClosureKernelGuards811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 100000000
def P0 : Expr 3 := (.mul (.int (1)) (.pow (.var 0) 1))
theorem P0_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] P0 ≠ 0 := by
  convert h.v_ne using 1
  all_goals simp [P0,eval]
  all_goals ring
def P1 : Expr 3 := (.mul (.int (1)) (.pow (.var 1) 1))
theorem P1_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] P1 ≠ 0 := by
  convert h.N_ne using 1
  all_goals simp [P1,eval]
  all_goals ring
def P2 : Expr 3 := (.add (.int (1)) (.mul (.int (1)) (.pow (.var 0) 1)))
theorem P2_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] P2 ≠ 0 := by
  convert h.plus using 1
  all_goals simp [P2,eval]
  all_goals ring
def P3 : Expr 3 := (.add (.int (-1)) (.mul (.int (1)) (.pow (.var 0) 1)))
theorem P3_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] P3 ≠ 0 := by
  convert h.minus using 1
  all_goals simp [P3,eval]
  all_goals ring
def P4 : Expr 3 := (.add (.int (1)) (.mul (.mul (.int (1)) (.pow (.var 0) 1)) (.pow (.var 1) 1)))
theorem P4_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] P4 ≠ 0 := by
  convert h.colorPlus using 1
  all_goals simp [P4,eval]
  all_goals ring
def P5 : Expr 3 := (.add (.int (-1)) (.mul (.mul (.int (1)) (.pow (.var 0) 1)) (.pow (.var 1) 1)))
theorem P5_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] P5 ≠ 0 := by
  convert h.colorMinus using 1
  all_goals simp [P5,eval]
  all_goals ring
def P6 : Expr 3 := (.add (.int (1)) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 1)))
theorem P6_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] P6 ≠ 0 := by
  convert h.color2Plus using 1
  all_goals simp [P6,eval]
  all_goals ring
def P7 : Expr 3 := (.add (.int (-1)) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 1)))
theorem P7_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] P7 ≠ 0 := by
  convert h.color2Minus using 1
  all_goals simp [P7,eval]
  all_goals ring
def P8 : Expr 3 := (.add (.int (1)) (.mul (.mul (.int (1)) (.pow (.var 0) 3)) (.pow (.var 1) 2)))
theorem P8_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] P8 ≠ 0 := by
  convert h.oddPlus using 1
  all_goals simp [P8,eval]
  all_goals ring
def P9 : Expr 3 := (.add (.int (-1)) (.mul (.mul (.int (1)) (.pow (.var 0) 3)) (.pow (.var 1) 2)))
theorem P9_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] P9 ≠ 0 := by
  convert h.oddMinus using 1
  all_goals simp [P9,eval]
  all_goals ring
def P10 : Expr 3 := (.add (.int (-1)) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.pow (.var 1) 2)))
theorem P10_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] P10 ≠ 0 := by
  convert h.frame using 1
  all_goals simp [P10,eval]
  all_goals ring
def P11 : Expr 3 := (.add (.int (-1)) (.mul (.int (2)) (.pow (.var 1) 2)))
theorem P11_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] P11 ≠ 0 := by
  convert h.half using 1
  all_goals simp [P11,eval]
  all_goals ring
def P12 : Expr 3 := (.add (.int (-2)) (.mul (.int (1)) (.pow (.var 0) 2)))
theorem P12_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] P12 ≠ 0 := by
  convert h.indexHalf using 1
  all_goals simp [P12,eval]
  all_goals ring
def P13 : Expr 3 := (.add (.int (-2)) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)))
theorem P13_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] P13 ≠ 0 := by
  convert h.mixedHalf using 1
  all_goals simp [P13,eval]
  all_goals ring
def P14 : Expr 3 := (.add (.int (1)) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 2)))
theorem P14_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] P14 ≠ 0 := by
  convert h.evenPlus using 1
  all_goals simp [P14,eval]
  all_goals ring
def P15 : Expr 3 := (.add (.add (.int (1)) (.mul (.int (-1)) (.pow (.var 0) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)))
theorem P15_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] P15 ≠ 0 := by
  convert h.extra using 1
  all_goals simp [P15,eval]
  all_goals ring
def P16 : Expr 3 := (.add (.add (.add (.int (1)) (.mul (.int (-1)) (.pow (.var 1) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 4)))
theorem P16_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] P16 ≠ 0 := by
  convert h.extra2 using 1
  all_goals simp [P16,eval]
  all_goals ring
end
end JonesRec.Holonomic.TargetClosureSourceDenominators811
