import JonesRec.Holonomic.ThirdColorGuard811
import JonesRec.Recon.PackedModularCircuit
/-! Original21 primitive factors from color174.
Source SHA256: 06369159567084fe53947536bd8e95fa206c4c0eb08dd9482de775f49c8989ce -/
namespace JonesRec.Holonomic.ThirdColorDenominatorFactors811
open Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 100000000
def P0 : Expr 3 := (.mul (.int (1)) (.pow (.var 1) 1))
theorem P0_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] P0 ≠ 0 := by
  convert h.N_ne using 1
  all_goals simp [P0,eval]
  all_goals ring
#print axioms P0_ne
def P1 : Expr 3 := (.mul (.int (1)) (.pow (.var 0) 1))
theorem P1_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] P1 ≠ 0 := by
  convert h.v_ne using 1
  all_goals simp [P1,eval]
  all_goals ring
#print axioms P1_ne
def P2 : Expr 3 := (.add (.int (-1)) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 1)))
theorem P2_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] P2 ≠ 0 := by
  convert h.color2Minus using 1
  all_goals simp [P2,eval]
  all_goals ring
#print axioms P2_ne
def P3 : Expr 3 := (.add (.int (1)) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 1)))
theorem P3_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] P3 ≠ 0 := by
  convert h.color2Plus using 1
  all_goals simp [P3,eval]
  all_goals ring
#print axioms P3_ne
def P4 : Expr 3 := (.add (.int (-1)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1)))
theorem P4_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] P4 ≠ 0 := by
  convert h.mixed using 1
  all_goals simp [P4,eval]
  all_goals ring
#print axioms P4_ne
def P5 : Expr 3 := (.add (.int (-1)) (.mul (.int (2)) (.pow (.var 2) 1)))
theorem P5_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] P5 ≠ 0 := by
  convert h.frame using 1
  all_goals simp [P5,eval]
  all_goals ring
#print axioms P5_ne
def P6 : Expr 3 := (.add (.int (-1)) (.mul (.mul (.int (1)) (.pow (.var 0) 3)) (.pow (.var 1) 2)))
theorem P6_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] P6 ≠ 0 := by
  convert h.oddMinus using 1
  all_goals simp [P6,eval]
  all_goals ring
#print axioms P6_ne
def P7 : Expr 3 := (.add (.int (1)) (.mul (.mul (.int (1)) (.pow (.var 0) 3)) (.pow (.var 1) 2)))
theorem P7_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] P7 ≠ 0 := by
  convert h.oddPlus using 1
  all_goals simp [P7,eval]
  all_goals ring
#print axioms P7_ne
def P8 : Expr 3 := (.add (.add (.int (1)) (.mul (.int (-1)) (.pow (.var 0) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)))
theorem P8_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] P8 ≠ 0 := by
  convert h.extra using 1
  all_goals simp [P8,eval]
  all_goals ring
#print axioms P8_ne
def P9 : Expr 3 := (.add (.add (.add (.int (1)) (.mul (.int (-1)) (.pow (.var 1) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 4)))
theorem P9_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] P9 ≠ 0 := by
  convert h.extra2 using 1
  all_goals simp [P9,eval]
  all_goals ring
#print axioms P9_ne
def P10 : Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)))
theorem P10_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] P10 ≠ 0 := by
  convert neg_ne_zero.mpr h.forward using 1
  all_goals simp [P10,eval]
  all_goals ring
#print axioms P10_ne
def P11 : Expr 3 := (.add (.int (1)) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)))
theorem P11_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] P11 ≠ 0 := by
  convert h.evenPlus using 1
  all_goals simp [P11,eval]
  all_goals ring
#print axioms P11_ne
def P12 : Expr 3 := (.mul (.int (1)) (.pow (.var 2) 1))
theorem P12_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] P12 ≠ 0 := by
  convert h.X_ne using 1
  all_goals simp [P12,eval]
  all_goals ring
#print axioms P12_ne
def P13 : Expr 3 := (.add (.int (-1)) (.mul (.mul (.int (1)) (.pow (.var 0) 1)) (.pow (.var 1) 1)))
theorem P13_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] P13 ≠ 0 := by
  convert h.colorMinus using 1
  all_goals simp [P13,eval]
  all_goals ring
#print axioms P13_ne
def P14 : Expr 3 := (.add (.int (1)) (.mul (.mul (.int (1)) (.pow (.var 0) 1)) (.pow (.var 1) 1)))
theorem P14_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] P14 ≠ 0 := by
  convert h.colorPlus using 1
  all_goals simp [P14,eval]
  all_goals ring
#print axioms P14_ne
def P15 : Expr 3 := (.add (.int (-1)) (.mul (.mul (.int (1)) (.pow (.var 0) 3)) (.pow (.var 1) 1)))
theorem P15_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] P15 ≠ 0 := by
  convert h.color3Minus using 1
  all_goals simp [P15,eval]
  all_goals ring
#print axioms P15_ne
def P16 : Expr 3 := (.add (.int (1)) (.mul (.mul (.int (1)) (.pow (.var 0) 3)) (.pow (.var 1) 1)))
theorem P16_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] P16 ≠ 0 := by
  convert h.color3Plus using 1
  all_goals simp [P16,eval]
  all_goals ring
#print axioms P16_ne
def P17 : Expr 3 := (.add (.int (-1)) (.mul (.mul (.int (1)) (.pow (.var 0) 5)) (.pow (.var 1) 2)))
theorem P17_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] P17 ≠ 0 := by
  convert h.odd5Minus using 1
  all_goals simp [P17,eval]
  all_goals ring
#print axioms P17_ne
def P18 : Expr 3 := (.add (.int (1)) (.mul (.mul (.int (1)) (.pow (.var 0) 5)) (.pow (.var 1) 2)))
theorem P18_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] P18 ≠ 0 := by
  convert h.odd5Plus using 1
  all_goals simp [P18,eval]
  all_goals ring
#print axioms P18_ne
def P19 : Expr 3 := (.add (.int (-1)) (.mul (.int (1)) (.pow (.var 0) 1)))
theorem P19_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] P19 ≠ 0 := by
  convert h.quantumMinus using 1
  all_goals simp [P19,eval]
  all_goals ring
#print axioms P19_ne
def P20 : Expr 3 := (.add (.int (1)) (.mul (.int (1)) (.pow (.var 0) 1)))
theorem P20_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] P20 ≠ 0 := by
  convert h.quantumPlus using 1
  all_goals simp [P20,eval]
  all_goals ring
#print axioms P20_ne
end
end JonesRec.Holonomic.ThirdColorDenominatorFactors811
