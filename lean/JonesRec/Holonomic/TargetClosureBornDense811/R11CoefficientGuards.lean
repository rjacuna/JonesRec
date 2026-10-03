import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch3
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch20
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch21
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch31
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch37
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch45
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch48
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch49
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch50
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch54
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch70
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch72
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch90
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch96
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch103
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch109
import JonesRec.Holonomic.TargetClosureSourceDenominators811.Batch136
import JonesRec.Holonomic.TargetClosureBornDense811.GuardSupport
namespace JonesRec.Holonomic.TargetClosureBornDense811.R11Guards
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
def Den1 : Recon.RationalCircuit.Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4)))
theorem Den1_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den1 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D28.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den1,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D28.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den9 : Recon.RationalCircuit.Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))
theorem Den9_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den9 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D161.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den9,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D161.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den17 : Recon.RationalCircuit.Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 4)))
theorem Den17_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den17 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D302.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den17,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D302.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den24 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 6))))
theorem Den24_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den24 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D365.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den24,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D365.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den35 : Recon.RationalCircuit.Expr 3 := (.int (1))
theorem Den35_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den35 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D252.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den35,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D252.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den56 : Recon.RationalCircuit.Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6)))
theorem Den56_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den56 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D162.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den56,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D162.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den57 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))))
theorem Den57_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den57 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D878.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den57,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D878.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den58 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))))
theorem Den58_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den58 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D878.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den58,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D878.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den59 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6))))
theorem Den59_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den59 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D562.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den59,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D562.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den60 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))) (.mul (.int (1)) (.mul (.pow (.var 0) 18) (.pow (.var 1) 12)))))
theorem Den60_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den60 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D1091.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den60,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D1091.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den61 : Recon.RationalCircuit.Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6)))
theorem Den61_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den61 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D162.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den61,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D162.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den62 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6))) (.mul (.int (-1)) (.mul (.pow (.var 0) 18) (.pow (.var 1) 10)))))
theorem Den62_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den62 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D564.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den62,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D564.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den63 : Recon.RationalCircuit.Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6)))
theorem Den63_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den63 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D170.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den63,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D170.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den64 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 8))))
theorem Den64_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den64 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D364.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den64,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D364.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den65 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 8))))
theorem Den65_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den65 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D364.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den65,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D364.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den66 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 8))) (.mul (.int (1)) (.mul (.pow (.var 0) 20) (.pow (.var 1) 12)))))
theorem Den66_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den66 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D397.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den66,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D397.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den67 : Recon.RationalCircuit.Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6)))
theorem Den67_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den67 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D170.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den67,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D170.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den68 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 2))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 6))) (.mul (.int (-1)) (.mul (.pow (.var 0) 20) (.pow (.var 1) 10)))))
theorem Den68_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den68 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D579.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den68,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D579.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den69 : Recon.RationalCircuit.Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 6)))
theorem Den69_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den69 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D403.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den69,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D403.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den70 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 4))) (.mul (.int (-1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 8))))
theorem Den70_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den70 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D404.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den70,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D404.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den71 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 8))))
theorem Den71_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den71 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D404.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den71,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D404.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den72 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 6))))
theorem Den72_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den72 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D389.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den72,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D389.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den73 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 4))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 8))) (.mul (.int (1)) (.mul (.pow (.var 0) 22) (.pow (.var 1) 12)))))
theorem Den73_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den73 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D436.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den73,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D436.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den74 : Recon.RationalCircuit.Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 6)))
theorem Den74_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den74 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D403.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den74,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D403.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den75 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 2))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 6))) (.mul (.int (-1)) (.mul (.pow (.var 0) 22) (.pow (.var 1) 10)))))
theorem Den75_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den75 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D724.scaled_denominator_ne v N Y h (-1) (by norm_num)
  convert hp using 1
  simp [Den75,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D724.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den76 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6)))))
theorem Den76_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den76 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D1092.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den76,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D1092.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den77 : Recon.RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6)))))
theorem Den77_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den77 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D825.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den77,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D825.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den78 : Recon.RationalCircuit.Expr 3 := (.add (.add (.mul (.int (-1)) (.pow (.var 0) 2)) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))))))
theorem Den78_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den78 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D1093.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den78,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D1093.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den79 : Recon.RationalCircuit.Expr 3 := (.add (.add (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6)))))
theorem Den79_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den79 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D770.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den79,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D770.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den80 : Recon.RationalCircuit.Expr 3 := (.add (.add (.mul (.int (-1)) (.pow (.var 0) 2)) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 8))) (.mul (.int (1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 10))))))
theorem Den80_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den80 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D1094.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den80,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D1094.original,Recon.PolynomialCircuit.eval]
  all_goals ring
def Den81 : Recon.RationalCircuit.Expr 3 := (.add (.add (.add (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.mul (.int (-2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))))) (.add (.add (.mul (.int (4)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.mul (.int (-2)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8)))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 8))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 10))) (.mul (.int (1)) (.mul (.pow (.var 0) 18) (.pow (.var 1) 12)))))))
theorem Den81_ne (v N Y : K) (h : TargetClosureKernelGuards811.SourceRegular v N) :
    Recon.RationalCircuit.eval ![v,N,Y] Den81 ≠ 0 := by
  have hp := TargetClosureSourceDenominators811.D1095.scaled_denominator_ne v N Y h (1) (by norm_num)
  convert hp using 1
  simp [Den81,Recon.RationalCircuit.eval,TargetClosureSourceDenominators811.D1095.original,Recon.PolynomialCircuit.eval]
  all_goals ring
end
end JonesRec.Holonomic.TargetClosureBornDense811.R11Guards
