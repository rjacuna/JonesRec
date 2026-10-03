import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch0
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch3
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch13
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch20
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch31
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch45
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch48
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch59
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch68
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch70
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch77
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch103
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch136
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch137
import JonesRec.Holonomic.TargetClosureBornDense811.GuardSupport
namespace JonesRec.Holonomic.TargetClosureBornDense811.R15Guards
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
def Den3 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))))
theorem Den3_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den3 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D544.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den3,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D544.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den16 : Recon.RationalCircuit.Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2)))
theorem Den16_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den16 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D163.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den16,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D163.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den18 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6))))
theorem Den18_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den18 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D562.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den18,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D562.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den22 : Recon.RationalCircuit.Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 2)))
theorem Den22_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den22 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D473.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den22,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D473.original,Recon.PolynomialCircuit.eval]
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
def Den35 : Recon.RationalCircuit.Expr 3 := (.int (1))
theorem Den35_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den35 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D252.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den35,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D252.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den40 : Recon.RationalCircuit.Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2)))
theorem Den40_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den40 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D163.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den40,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D163.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den42 : Recon.RationalCircuit.Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 2)))
theorem Den42_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den42 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D473.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den42,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D473.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den45 : Recon.RationalCircuit.Expr 3 := (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))
theorem Den45_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den45 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D5.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den45,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D5.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den52 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 0) 1)) (.mul (.int (1)) (.mul (.pow (.var 0) 7) (.pow (.var 1) 4))))
theorem Den52_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den52 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D1090.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den52,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D1090.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den59 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6))))
theorem Den59_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den59 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D562.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den59,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D562.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den72 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 6))))
theorem Den72_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den72 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D389.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den72,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D389.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den76 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6)))))
theorem Den76_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den76 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D1092.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den76,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D1092.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den78 : Recon.RationalCircuit.Expr 3 := (.add (.add (.mul (.int (-1)) (.pow (.var 0) 2)) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))))))
theorem Den78_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den78 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D1093.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den78,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D1093.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den84 : Recon.RationalCircuit.Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 2)))
theorem Den84_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den84 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D618.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den84,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D618.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den85 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 0) 3)) (.mul (.int (1)) (.mul (.pow (.var 0) 9) (.pow (.var 1) 4))))
theorem Den85_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den85 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D1096.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den85,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D1096.original,Recon.PolynomialCircuit.eval]
  all_goals ring
end
end JonesRec.Holonomic.TargetClosureBornDense811.R15Guards
