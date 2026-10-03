import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch0
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch1
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch2
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch3
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch20
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch31
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch45
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch68
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch70
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch119
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch137
import JonesRec.Holonomic.TargetClosureBornDense811.GuardSupport
namespace JonesRec.Holonomic.TargetClosureBornDense811.R17Guards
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
def Den2 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))))
theorem Den2_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den2 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D544.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den2,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D544.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den8 : Recon.RationalCircuit.Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))
theorem Den8_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den8 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D4.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den8,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D4.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den10 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))))
theorem Den10_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den10 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D953.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den10,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D953.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den24 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 6))))
theorem Den24_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den24 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D365.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den24,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D365.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den32 : Recon.RationalCircuit.Expr 3 := (.add (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6)))))
theorem Den32_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den32 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D16.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den32,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D16.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den35 : Recon.RationalCircuit.Expr 3 := (.int (1))
theorem Den35_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den35 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D252.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den35,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D252.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den36 : Recon.RationalCircuit.Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))
theorem Den36_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den36 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D27.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den36,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D27.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den40 : Recon.RationalCircuit.Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2)))
theorem Den40_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den40 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D163.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den40,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D163.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den43 : Recon.RationalCircuit.Expr 3 := (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))
theorem Den43_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den43 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D8.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den43,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D8.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den59 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6))))
theorem Den59_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den59 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D562.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den59,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D562.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den86 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))))
theorem Den86_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den86 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D1097.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den86,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D1097.original,Recon.PolynomialCircuit.eval]
  all_goals ring
end
end JonesRec.Holonomic.TargetClosureBornDense811.R17Guards
