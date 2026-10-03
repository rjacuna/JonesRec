import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch0
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch2
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch3
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch13
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch14
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch20
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch31
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch37
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch45
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch55
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch59
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch67
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch68
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch70
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch72
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch84
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch85
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch90
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch103
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch119
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch135
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch136
import JonesRec.Holonomic.TargetClosureBornDense811.GuardSupport
namespace JonesRec.Holonomic.TargetClosureBornDense811.R0Guards
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
def Den0 : Recon.RationalCircuit.Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))
theorem Den0_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den0 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D27.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den0,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D27.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den1 : Recon.RationalCircuit.Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4)))
theorem Den1_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den1 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D28.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den1,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D28.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den2 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))))
theorem Den2_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den2 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D544.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den2,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D544.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den3 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))))
theorem Den3_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den3 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D544.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den3,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D544.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den4 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 4))))
theorem Den4_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den4 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D679.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den4,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D679.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den5 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 10)))))
theorem Den5_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den5 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D1087.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den5,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D1087.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den6 : Recon.RationalCircuit.Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4)))
theorem Den6_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den6 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D28.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den6,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D28.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den7 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 0) 4)) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 4))) (.mul (.int (-1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 8)))))
theorem Den7_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den7 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D547.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den7,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D547.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den8 : Recon.RationalCircuit.Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))
theorem Den8_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den8 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D4.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den8,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D4.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den9 : Recon.RationalCircuit.Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))
theorem Den9_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den9 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D161.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den9,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D161.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den10 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))))
theorem Den10_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den10 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D953.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den10,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D953.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den11 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))))
theorem Den11_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den11 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D953.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den11,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D953.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den12 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))))
theorem Den12_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den12 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D250.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den12,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D250.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den13 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 10)))))
theorem Den13_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den13 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D1088.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den13,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D1088.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den14 : Recon.RationalCircuit.Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))
theorem Den14_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den14 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D161.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den14,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D161.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den15 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 0) 2)) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 8)))))
theorem Den15_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den15 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D1089.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den15,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D1089.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den16 : Recon.RationalCircuit.Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2)))
theorem Den16_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den16 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D163.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den16,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D163.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den17 : Recon.RationalCircuit.Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 4)))
theorem Den17_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den17 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D302.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den17,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D302.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den18 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6))))
theorem Den18_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den18 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D562.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den18,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D562.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den19 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 4))))
theorem Den19_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den19 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D683.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den19,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D683.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den20 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 18) (.pow (.var 1) 10)))))
theorem Den20_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den20 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D564.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den20,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D564.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den21 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.pow (.var 0) 6)) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 18) (.pow (.var 1) 8)))))
theorem Den21_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den21 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D565.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den21,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D565.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den22 : Recon.RationalCircuit.Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 2)))
theorem Den22_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den22 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D473.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den22,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D473.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den23 : Recon.RationalCircuit.Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 4)))
theorem Den23_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den23 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D442.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den23,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D442.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den24 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 6))))
theorem Den24_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den24 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D365.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den24,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D365.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den25 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 6))))
theorem Den25_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den25 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D365.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den25,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D365.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den26 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 4))))
theorem Den26_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den26 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D723.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den26,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D723.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den27 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 2))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 20) (.pow (.var 1) 10)))))
theorem Den27_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den27 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D579.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den27,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D579.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den28 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 0) 8)) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 4))) (.mul (.int (-1)) (.mul (.pow (.var 0) 20) (.pow (.var 1) 8)))))
theorem Den28_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den28 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D540.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den28,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D540.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den29 : Recon.RationalCircuit.Expr 3 := (.add (.int (1)) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4)))))
theorem Den29_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den29 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D109.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den29,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D109.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den30 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.pow (.var 0) 2)) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))))
theorem Den30_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den30 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D827.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den30,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D827.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den31 : Recon.RationalCircuit.Expr 3 := (.add (.add (.int (-1)) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8))))))
theorem Den31_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den31 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D110.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den31,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D110.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den32 : Recon.RationalCircuit.Expr 3 := (.add (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6)))))
theorem Den32_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den32 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D16.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den32,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D16.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den33 : Recon.RationalCircuit.Expr 3 := (.add (.add (.int (-1)) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))) (.mul (.int (1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 10))))))
theorem Den33_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den33 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D105.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den33,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D105.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den34 : Recon.RationalCircuit.Expr 3 := (.add (.add (.add (.int (1)) (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))) (.add (.add (.mul (.int (4)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.int (-2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8)))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 10))) (.mul (.int (1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 12)))))))
theorem Den34_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den34 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D114.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den34,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D114.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den35 : Recon.RationalCircuit.Expr 3 := (.int (1))
theorem Den35_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den35 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D252.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den35,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D252.original,Recon.PolynomialCircuit.eval]
  all_goals ring
end
end JonesRec.Holonomic.TargetClosureBornDense811.R0Guards
