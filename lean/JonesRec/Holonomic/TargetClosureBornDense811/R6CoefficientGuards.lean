import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch0
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch1
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch2
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch3
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch31
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch84
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch85
import JonesRec.Holonomic.TargetClosureBornDense811.GuardSupport
namespace JonesRec.Holonomic.TargetClosureBornDense811.R6Guards
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
def Den4 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 4))))
theorem Den4_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den4 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D679.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den4,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D679.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den12 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))))
theorem Den12_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den12 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D250.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den12,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D250.original,Recon.PolynomialCircuit.eval]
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
def Den37 : Recon.RationalCircuit.Expr 3 := (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))
theorem Den37_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den37 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D5.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den37,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D5.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den39 : Recon.RationalCircuit.Expr 3 := (.mul (.int (1)) (.pow (.var 0) 2))
theorem Den39_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den39 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D18.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den39,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D18.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den41 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))))
theorem Den41_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den41 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D250.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den41,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D250.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den43 : Recon.RationalCircuit.Expr 3 := (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))
theorem Den43_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den43 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D8.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den43,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D8.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den44 : Recon.RationalCircuit.Expr 3 := (.mul (.int (-1)) (.pow (.var 0) 4))
theorem Den44_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den44 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D29.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den44,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D29.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den46 : Recon.RationalCircuit.Expr 3 := (.mul (.int (-1)) (.pow (.var 0) 2))
theorem Den46_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den46 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D18.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den46,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D18.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den49 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 4))))
theorem Den49_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den49 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D679.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den49,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D679.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den54 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 4))))
theorem Den54_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den54 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D683.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den54,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D683.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den55 : Recon.RationalCircuit.Expr 3 := (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))
theorem Den55_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den55 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D8.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den55,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D8.original,Recon.PolynomialCircuit.eval]
  all_goals ring
end
end JonesRec.Holonomic.TargetClosureBornDense811.R6Guards
