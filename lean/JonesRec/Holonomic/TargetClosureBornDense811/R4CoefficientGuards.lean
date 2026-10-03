import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch0
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch2
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch3
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch13
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch31
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch84
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch85
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch90
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch99
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch105
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch136
import JonesRec.Holonomic.TargetClosureBornDense811.GuardSupport
namespace JonesRec.Holonomic.TargetClosureBornDense811.R4Guards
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
def Den19 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 4))))
theorem Den19_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den19 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D683.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den19,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D683.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den26 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 4))))
theorem Den26_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den26 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D723.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den26,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D723.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den29 : Recon.RationalCircuit.Expr 3 := (.add (.int (1)) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4)))))
theorem Den29_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den29 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D109.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den29,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D109.original,Recon.PolynomialCircuit.eval]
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
def Den44 : Recon.RationalCircuit.Expr 3 := (.mul (.int (-1)) (.pow (.var 0) 4))
theorem Den44_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den44 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D29.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den44,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D29.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den45 : Recon.RationalCircuit.Expr 3 := (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))
theorem Den45_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den45 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D5.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den45,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D5.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den46 : Recon.RationalCircuit.Expr 3 := (.mul (.int (-1)) (.pow (.var 0) 2))
theorem Den46_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den46 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D18.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den46,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D18.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den47 : Recon.RationalCircuit.Expr 3 := (.mul (.int (1)) (.pow (.var 0) 4))
theorem Den47_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den47 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D29.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den47,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D29.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den48 : Recon.RationalCircuit.Expr 3 := (.mul (.int (-1)) (.pow (.var 0) 6))
theorem Den48_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den48 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D799.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den48,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D799.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den49 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 4))))
theorem Den49_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den49 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D679.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den49,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D679.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den50 : Recon.RationalCircuit.Expr 3 := (.mul (.int (1)) (.pow (.var 0) 6))
theorem Den50_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den50 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D799.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den50,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D799.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den51 : Recon.RationalCircuit.Expr 3 := (.mul (.int (-1)) (.pow (.var 0) 8))
theorem Den51_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den51 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D840.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den51,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D840.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den52 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 0) 1)) (.mul (.int (1)) (.mul (.pow (.var 0) 7) (.pow (.var 1) 4))))
theorem Den52_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den52 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D1090.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den52,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D1090.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den53 : Recon.RationalCircuit.Expr 3 := (.add (.int (-1)) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4)))))
theorem Den53_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den53 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D109.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den53,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D109.original,Recon.PolynomialCircuit.eval]
  all_goals ring
end
end JonesRec.Holonomic.TargetClosureBornDense811.R4Guards
