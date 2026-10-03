import JonesRec.Holonomic.TargetClosureSourceDenominators811.Atoms
namespace JonesRec.Holonomic.SecondSourceTwoPrimitiveCoefficientGuards811
open Recon.PolynomialCircuit TargetClosureKernelGuards811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
def Den0 : Expr 3 := (.int (1))
theorem Den0_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den0 ≠ 0 := by
  have he : eval ![v,N,Z] Den0=(1 : K)*Z^0 := by
    simp [Den0,eval] <;> ring
  rw [he]
  exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 0 hZ))
def Den1 : Expr 3 := (.mul (.int (-1)) (.pow (.var 2) 1))
theorem Den1_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den1 ≠ 0 := by
  have he : eval ![v,N,Z] Den1=(-1 : K)*Z^1 := by
    simp [Den1,eval] <;> ring
  rw [he]
  exact (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 hZ))
def Den2 : Expr 3 := (.mul (.int (-1)) (.pow (.var 0) 2))
theorem Den2_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den2 ≠ 0 := by
  have he : eval ![v,N,Z] Den2=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*Z^0 := by
    simp [Den2,eval,TargetClosureSourceDenominators811.P0] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den3 : Expr 3 := (.mul (.int (1)) (.pow (.var 0) 2))
theorem Den3_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den3 ≠ 0 := by
  have he : eval ![v,N,Z] Den3=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*Z^0 := by
    simp [Den3,eval,TargetClosureSourceDenominators811.P0] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den4 : Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1)))
theorem Den4_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den4 ≠ 0 := by
  have he : eval ![v,N,Z] Den4=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*Z^1 := by
    simp [Den4,eval,TargetClosureSourceDenominators811.P0] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den5 : Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1)))
theorem Den5_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den5 ≠ 0 := by
  have he : eval ![v,N,Z] Den5=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*Z^1 := by
    simp [Den5,eval,TargetClosureSourceDenominators811.P0] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den6 : Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))
theorem Den6_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den6 ≠ 0 := by
  have he : eval ![v,N,Z] Den6=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*Z^0 := by
    simp [Den6,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den7 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.int (1)))
theorem Den7_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den7 ≠ 0 := by
  have he : eval ![v,N,Z] Den7=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^1*Z^0 := by
    simp [Den7,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den8 : Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))
theorem Den8_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den8 ≠ 0 := by
  have he : eval ![v,N,Z] Den8=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*Z^0 := by
    simp [Den8,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den9 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.int (-1)))
theorem Den9_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den9 ≠ 0 := by
  have he : eval ![v,N,Z] Den9=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^1*Z^0 := by
    simp [Den9,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den10 : Expr 3 := (.mul (.int (-1)) (.pow (.var 0) 4))
theorem Den10_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den10 ≠ 0 := by
  have he : eval ![v,N,Z] Den10=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*Z^0 := by
    simp [Den10,eval,TargetClosureSourceDenominators811.P0] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den11 : Expr 3 := (.mul (.int (1)) (.pow (.var 0) 4))
theorem Den11_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den11 ≠ 0 := by
  have he : eval ![v,N,Z] Den11=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*Z^0 := by
    simp [Den11,eval,TargetClosureSourceDenominators811.P0] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den12 : Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 1)))
theorem Den12_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den12 ≠ 0 := by
  have he : eval ![v,N,Z] Den12=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*Z^1 := by
    simp [Den12,eval,TargetClosureSourceDenominators811.P0] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den13 : Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 1)))
theorem Den13_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den13 ≠ 0 := by
  have he : eval ![v,N,Z] Den13=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*Z^1 := by
    simp [Den13,eval,TargetClosureSourceDenominators811.P0] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den14 : Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))
theorem Den14_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den14 ≠ 0 := by
  have he : eval ![v,N,Z] Den14=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*Z^0 := by
    simp [Den14,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den15 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (1)) (.pow (.var 0) 2)))
theorem Den15_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den15 ≠ 0 := by
  have he : eval ![v,N,Z] Den15=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^1*Z^0 := by
    simp [Den15,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den16 : Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))
theorem Den16_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den16 ≠ 0 := by
  have he : eval ![v,N,Z] Den16=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*Z^0 := by
    simp [Den16,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den17 : Expr 3 := (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))
theorem Den17_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den17 ≠ 0 := by
  have he : eval ![v,N,Z] Den17=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*Z^1 := by
    simp [Den17,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den18 : Expr 3 := (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))
theorem Den18_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den18 ≠ 0 := by
  have he : eval ![v,N,Z] Den18=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*Z^1 := by
    simp [Den18,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den19 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))
theorem Den19_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den19 ≠ 0 := by
  have he : eval ![v,N,Z] Den19=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^1*Z^0 := by
    simp [Den19,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den20 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.int (-1))))
theorem Den20_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den20 ≠ 0 := by
  have he : eval ![v,N,Z] Den20=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*Z^0 := by
    simp [Den20,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den21 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.int (1))))
theorem Den21_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den21 ≠ 0 := by
  have he : eval ![v,N,Z] Den21=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*Z^0 := by
    simp [Den21,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den22 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.pow (.var 2) 1))))
theorem Den22_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den22 ≠ 0 := by
  have he : eval ![v,N,Z] Den22=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*Z^1 := by
    simp [Den22,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den23 : Expr 3 := (.mul (.int (-1)) (.pow (.var 0) 6))
theorem Den23_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den23 ≠ 0 := by
  have he : eval ![v,N,Z] Den23=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*Z^0 := by
    simp [Den23,eval,TargetClosureSourceDenominators811.P0] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den24 : Expr 3 := (.mul (.int (1)) (.pow (.var 0) 6))
theorem Den24_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den24 ≠ 0 := by
  have he : eval ![v,N,Z] Den24=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*Z^0 := by
    simp [Den24,eval,TargetClosureSourceDenominators811.P0] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den25 : Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 2) 1)))
theorem Den25_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den25 ≠ 0 := by
  have he : eval ![v,N,Z] Den25=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*Z^1 := by
    simp [Den25,eval,TargetClosureSourceDenominators811.P0] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den26 : Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 2) 1)))
theorem Den26_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den26 ≠ 0 := by
  have he : eval ![v,N,Z] Den26=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*Z^1 := by
    simp [Den26,eval,TargetClosureSourceDenominators811.P0] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den27 : Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2)))
theorem Den27_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den27 ≠ 0 := by
  have he : eval ![v,N,Z] Den27=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*Z^0 := by
    simp [Den27,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den28 : Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2)))
theorem Den28_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den28 ≠ 0 := by
  have he : eval ![v,N,Z] Den28=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*Z^0 := by
    simp [Den28,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den29 : Expr 3 := (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))
theorem Den29_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den29 ≠ 0 := by
  have he : eval ![v,N,Z] Den29=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*Z^1 := by
    simp [Den29,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den30 : Expr 3 := (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))
theorem Den30_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den30 ≠ 0 := by
  have he : eval ![v,N,Z] Den30=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*Z^1 := by
    simp [Den30,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den31 : Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))
theorem Den31_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den31 ≠ 0 := by
  have he : eval ![v,N,Z] Den31=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*Z^0 := by
    simp [Den31,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den32 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.int (1)))
theorem Den32_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den32 ≠ 0 := by
  have he : eval ![v,N,Z] Den32=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^0 := by
    simp [Den32,eval,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den33 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))))
theorem Den33_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den33 ≠ 0 := by
  have he : eval ![v,N,Z] Den33=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^1*Z^0 := by
    simp [Den33,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den34 : Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))
theorem Den34_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den34 ≠ 0 := by
  have he : eval ![v,N,Z] Den34=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*Z^0 := by
    simp [Den34,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den35 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.int (-1)))
theorem Den35_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den35 ≠ 0 := by
  have he : eval ![v,N,Z] Den35=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^0 := by
    simp [Den35,eval,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den36 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (1)) (.pow (.var 0) 2))))
theorem Den36_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den36 ≠ 0 := by
  have he : eval ![v,N,Z] Den36=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*Z^0 := by
    simp [Den36,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den37 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (1)) (.pow (.var 2) 1)))
theorem Den37_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den37 ≠ 0 := by
  have he : eval ![v,N,Z] Den37=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den37,eval,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den38 : Expr 3 := (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))
theorem Den38_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den38 ≠ 0 := by
  have he : eval ![v,N,Z] Den38=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*Z^1 := by
    simp [Den38,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den39 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (-1)) (.pow (.var 2) 1)))
theorem Den39_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den39 ≠ 0 := by
  have he : eval ![v,N,Z] Den39=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den39,eval,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den40 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1)))))
theorem Den40_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den40 ≠ 0 := by
  have he : eval ![v,N,Z] Den40=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*Z^1 := by
    simp [Den40,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den41 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))))
theorem Den41_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den41 ≠ 0 := by
  have he : eval ![v,N,Z] Den41=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*Z^0 := by
    simp [Den41,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den42 : Expr 3 := (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.pow (.var 2) 1))))
theorem Den42_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den42 ≠ 0 := by
  have he : eval ![v,N,Z] Den42=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den42,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den43 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 1) (.pow (.var 2) 1))))
theorem Den43_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den43 ≠ 0 := by
  have he : eval ![v,N,Z] Den43=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den43,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den44 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 1) (.pow (.var 2) 1))))
theorem Den44_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den44 ≠ 0 := by
  have he : eval ![v,N,Z] Den44=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den44,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den45 : Expr 3 := (.mul (.int (-1)) (.pow (.var 0) 8))
theorem Den45_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den45 ≠ 0 := by
  have he : eval ![v,N,Z] Den45=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^8*Z^0 := by
    simp [Den45,eval,TargetClosureSourceDenominators811.P0] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den46 : Expr 3 := (.mul (.int (1)) (.pow (.var 0) 8))
theorem Den46_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den46 ≠ 0 := by
  have he : eval ![v,N,Z] Den46=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^8*Z^0 := by
    simp [Den46,eval,TargetClosureSourceDenominators811.P0] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den47 : Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 2)))
theorem Den47_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den47 ≠ 0 := by
  have he : eval ![v,N,Z] Den47=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^8*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*Z^0 := by
    simp [Den47,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den48 : Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 2)))
theorem Den48_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den48 ≠ 0 := by
  have he : eval ![v,N,Z] Den48=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^8*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*Z^0 := by
    simp [Den48,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den49 : Expr 3 := (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))
theorem Den49_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den49 ≠ 0 := by
  have he : eval ![v,N,Z] Den49=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^8*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*Z^1 := by
    simp [Den49,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den50 : Expr 3 := (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))
theorem Den50_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den50 ≠ 0 := by
  have he : eval ![v,N,Z] Den50=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^8*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*Z^1 := by
    simp [Den50,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den51 : Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4)))
theorem Den51_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den51 ≠ 0 := by
  have he : eval ![v,N,Z] Den51=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^8*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*Z^0 := by
    simp [Den51,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den52 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (1)) (.pow (.var 0) 2)))
theorem Den52_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den52 ≠ 0 := by
  have he : eval ![v,N,Z] Den52=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^0 := by
    simp [Den52,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den53 : Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4)))
theorem Den53_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den53 ≠ 0 := by
  have he : eval ![v,N,Z] Den53=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^8*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*Z^0 := by
    simp [Den53,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den54 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (-1)) (.pow (.var 0) 2)))
theorem Den54_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den54 ≠ 0 := by
  have he : eval ![v,N,Z] Den54=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^0 := by
    simp [Den54,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den55 : Expr 3 := (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))
theorem Den55_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den55 ≠ 0 := by
  have he : eval ![v,N,Z] Den55=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^8*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*Z^1 := by
    simp [Den55,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den56 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1))))
theorem Den56_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den56 ≠ 0 := by
  have he : eval ![v,N,Z] Den56=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den56,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den57 : Expr 3 := (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))
theorem Den57_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den57 ≠ 0 := by
  have he : eval ![v,N,Z] Den57=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^8*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*Z^1 := by
    simp [Den57,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den58 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1))))
theorem Den58_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den58 ≠ 0 := by
  have he : eval ![v,N,Z] Den58=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den58,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den59 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))
theorem Den59_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den59 ≠ 0 := by
  have he : eval ![v,N,Z] Den59=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^0 := by
    simp [Den59,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den60 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))
theorem Den60_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den60 ≠ 0 := by
  have he : eval ![v,N,Z] Den60=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^0 := by
    simp [Den60,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den61 : Expr 3 := (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.int (1))))
theorem Den61_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den61 ≠ 0 := by
  have he : eval ![v,N,Z] Den61=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^0 := by
    simp [Den61,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den62 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))
theorem Den62_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den62 ≠ 0 := by
  have he : eval ![v,N,Z] Den62=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den62,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den63 : Expr 3 := (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1)))))
theorem Den63_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den63 ≠ 0 := by
  have he : eval ![v,N,Z] Den63=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den63,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den64 : Expr 3 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.pow (.var 2) 1))))
theorem Den64_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den64 ≠ 0 := by
  have he : eval ![v,N,Z] Den64=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den64,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den65 : Expr 3 := (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.pow (.var 2) 1))))
theorem Den65_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den65 ≠ 0 := by
  have he : eval ![v,N,Z] Den65=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den65,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den66 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 4))) (.mul (.int (1)) (.pow (.var 0) 4)))
theorem Den66_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den66 ≠ 0 := by
  have he : eval ![v,N,Z] Den66=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^0 := by
    simp [Den66,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den67 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 4))) (.mul (.int (-1)) (.pow (.var 0) 4)))
theorem Den67_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den67 ≠ 0 := by
  have he : eval ![v,N,Z] Den67=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^0 := by
    simp [Den67,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den68 : Expr 3 := (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))
theorem Den68_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den68 ≠ 0 := by
  have he : eval ![v,N,Z] Den68=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^10*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*Z^1 := by
    simp [Den68,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 10 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den69 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 1))))
theorem Den69_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den69 ≠ 0 := by
  have he : eval ![v,N,Z] Den69=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den69,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den70 : Expr 3 := (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))
theorem Den70_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den70 ≠ 0 := by
  have he : eval ![v,N,Z] Den70=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^10*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*Z^1 := by
    simp [Den70,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den71 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 1))))
theorem Den71_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den71 ≠ 0 := by
  have he : eval ![v,N,Z] Den71=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den71,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den72 : Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6)))
theorem Den72_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den72 ≠ 0 := by
  have he : eval ![v,N,Z] Den72=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^10*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^6*Z^0 := by
    simp [Den72,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 10 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den73 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))))
theorem Den73_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den73 ≠ 0 := by
  have he : eval ![v,N,Z] Den73=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^0 := by
    simp [Den73,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den74 : Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6)))
theorem Den74_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den74 ≠ 0 := by
  have he : eval ![v,N,Z] Den74=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^10*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^6*Z^0 := by
    simp [Den74,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den75 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))))
theorem Den75_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den75 ≠ 0 := by
  have he : eval ![v,N,Z] Den75=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^0 := by
    simp [Den75,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den76 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2)))))
theorem Den76_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den76 ≠ 0 := by
  have he : eval ![v,N,Z] Den76=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*Z^0 := by
    simp [Den76,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den77 : Expr 3 := (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (1)) (.pow (.var 0) 2))))
theorem Den77_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den77 ≠ 0 := by
  have he : eval ![v,N,Z] Den77=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^0 := by
    simp [Den77,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den78 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))
theorem Den78_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den78 ≠ 0 := by
  have he : eval ![v,N,Z] Den78=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den78,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den79 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))
theorem Den79_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den79 ≠ 0 := by
  have he : eval ![v,N,Z] Den79=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den79,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den80 : Expr 3 := (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.int (-1)))))
theorem Den80_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den80 ≠ 0 := by
  have he : eval ![v,N,Z] Den80=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^0 := by
    simp [Den80,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den81 : Expr 3 := (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.pow (.var 2) 1)))))
theorem Den81_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den81 ≠ 0 := by
  have he : eval ![v,N,Z] Den81=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den81,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den82 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 2) 1))))
theorem Den82_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den82 ≠ 0 := by
  have he : eval ![v,N,Z] Den82=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den82,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den83 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 2) 1))))
theorem Den83_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den83 ≠ 0 := by
  have he : eval ![v,N,Z] Den83=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den83,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den84 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))))
theorem Den84_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den84 ≠ 0 := by
  have he : eval ![v,N,Z] Den84=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^0 := by
    simp [Den84,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den85 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))))
theorem Den85_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den85 ≠ 0 := by
  have he : eval ![v,N,Z] Den85=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^0 := by
    simp [Den85,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den86 : Expr 3 := (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))
theorem Den86_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den86 ≠ 0 := by
  have he : eval ![v,N,Z] Den86=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^12*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^6*Z^1 := by
    simp [Den86,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 12 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den87 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))
theorem Den87_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den87 ≠ 0 := by
  have he : eval ![v,N,Z] Den87=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den87,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den88 : Expr 3 := (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))
theorem Den88_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den88 ≠ 0 := by
  have he : eval ![v,N,Z] Den88=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^12*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^6*Z^1 := by
    simp [Den88,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 12 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den89 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))
theorem Den89_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den89 ≠ 0 := by
  have he : eval ![v,N,Z] Den89=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den89,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den90 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))
theorem Den90_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den90 ≠ 0 := by
  have he : eval ![v,N,Z] Den90=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^0 := by
    simp [Den90,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den91 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.int (-1))))
theorem Den91_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den91 ≠ 0 := by
  have he : eval ![v,N,Z] Den91=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^0 := by
    simp [Den91,eval,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den92 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.int (1))))
theorem Den92_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den92 ≠ 0 := by
  have he : eval ![v,N,Z] Den92=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^0 := by
    simp [Den92,eval,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den93 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))
theorem Den93_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den93 ≠ 0 := by
  have he : eval ![v,N,Z] Den93=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^0 := by
    simp [Den93,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den94 : Expr 3 := (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (-1)) (.pow (.var 0) 2)))))
theorem Den94_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den94 ≠ 0 := by
  have he : eval ![v,N,Z] Den94=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^0 := by
    simp [Den94,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den95 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))
theorem Den95_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den95 ≠ 0 := by
  have he : eval ![v,N,Z] Den95=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den95,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den96 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (-1)) (.pow (.var 2) 1))))
theorem Den96_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den96 ≠ 0 := by
  have he : eval ![v,N,Z] Den96=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den96,eval,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den97 : Expr 3 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 1)))))
theorem Den97_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den97 ≠ 0 := by
  have he : eval ![v,N,Z] Den97=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den97,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den98 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (1)) (.pow (.var 2) 1))))
theorem Den98_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den98 ≠ 0 := by
  have he : eval ![v,N,Z] Den98=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den98,eval,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den99 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))
theorem Den99_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den99 ≠ 0 := by
  have he : eval ![v,N,Z] Den99=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den99,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den100 : Expr 3 := (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 1)))))
theorem Den100_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den100 ≠ 0 := by
  have he : eval ![v,N,Z] Den100=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den100,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den101 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.pow (.var 2) 1)))))
theorem Den101_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den101 ≠ 0 := by
  have he : eval ![v,N,Z] Den101=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den101,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den102 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.pow (.var 2) 1)))))
theorem Den102_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den102 ≠ 0 := by
  have he : eval ![v,N,Z] Den102=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den102,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den103 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 13)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 1) (.pow (.var 2) 1)))))
theorem Den103_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den103 ≠ 0 := by
  have he : eval ![v,N,Z] Den103=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den103,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den104 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 13)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 1) (.pow (.var 2) 1)))))
theorem Den104_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den104 ≠ 0 := by
  have he : eval ![v,N,Z] Den104=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den104,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den105 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))
theorem Den105_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den105 ≠ 0 := by
  have he : eval ![v,N,Z] Den105=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^8*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den105,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den106 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))
theorem Den106_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den106 ≠ 0 := by
  have he : eval ![v,N,Z] Den106=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^8*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den106,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den107 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 8))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (-1)) (.pow (.var 0) 2))))
theorem Den107_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den107 ≠ 0 := by
  have he : eval ![v,N,Z] Den107=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^0 := by
    simp [Den107,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den108 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 8))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (1)) (.pow (.var 0) 2))))
theorem Den108_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den108 ≠ 0 := by
  have he : eval ![v,N,Z] Den108=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^0 := by
    simp [Den108,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den109 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))
theorem Den109_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den109 ≠ 0 := by
  have he : eval ![v,N,Z] Den109=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^8*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den109,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den110 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1)))))
theorem Den110_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den110 ≠ 0 := by
  have he : eval ![v,N,Z] Den110=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den110,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den111 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1)))))
theorem Den111_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den111 ≠ 0 := by
  have he : eval ![v,N,Z] Den111=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den111,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den112 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))
theorem Den112_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den112 ≠ 0 := by
  have he : eval ![v,N,Z] Den112=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^8*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den112,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den113 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 10))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))))
theorem Den113_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den113 ≠ 0 := by
  have he : eval ![v,N,Z] Den113=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^0 := by
    simp [Den113,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den114 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 10))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))))
theorem Den114_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den114 ≠ 0 := by
  have he : eval ![v,N,Z] Den114=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^0 := by
    simp [Den114,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den115 : Expr 3 := (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 10))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))) (.mul (.int (-2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.int (-1)))))
theorem Den115_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den115 ≠ 0 := by
  have he : eval ![v,N,Z] Den115=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^0 := by
    simp [Den115,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den116 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))
theorem Den116_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den116 ≠ 0 := by
  have he : eval ![v,N,Z] Den116=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den116,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den117 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1))))))
theorem Den117_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den117 ≠ 0 := by
  have he : eval ![v,N,Z] Den117=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den117,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den118 : Expr 3 := (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))))
theorem Den118_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den118 ≠ 0 := by
  have he : eval ![v,N,Z] Den118=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den118,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den119 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.pow (.var 2) 1)))))
theorem Den119_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den119 ≠ 0 := by
  have he : eval ![v,N,Z] Den119=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den119,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den120 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.pow (.var 2) 1)))))
theorem Den120_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den120 ≠ 0 := by
  have he : eval ![v,N,Z] Den120=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den120,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den121 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))))
theorem Den121_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den121 ≠ 0 := by
  have he : eval ![v,N,Z] Den121=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den121,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den122 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 15)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 3) (.pow (.var 2) 1)))))
theorem Den122_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den122 ≠ 0 := by
  have he : eval ![v,N,Z] Den122=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den122,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den123 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 15)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 3) (.pow (.var 2) 1)))))
theorem Den123_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den123 ≠ 0 := by
  have he : eval ![v,N,Z] Den123=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den123,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den124 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 8))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 4))) (.mul (.int (-1)) (.pow (.var 0) 4))))
theorem Den124_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den124 ≠ 0 := by
  have he : eval ![v,N,Z] Den124=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^0 := by
    simp [Den124,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den125 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 8))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 4))) (.mul (.int (1)) (.pow (.var 0) 4))))
theorem Den125_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den125 ≠ 0 := by
  have he : eval ![v,N,Z] Den125=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^0 := by
    simp [Den125,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den126 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))
theorem Den126_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den126 ≠ 0 := by
  have he : eval ![v,N,Z] Den126=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^10*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den126,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 10 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den127 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 1)))))
theorem Den127_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den127 ≠ 0 := by
  have he : eval ![v,N,Z] Den127=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den127,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den128 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 1)))))
theorem Den128_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den128 ≠ 0 := by
  have he : eval ![v,N,Z] Den128=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den128,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den129 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))
theorem Den129_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den129 ≠ 0 := by
  have he : eval ![v,N,Z] Den129=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^10*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den129,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den130 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 10))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))))
theorem Den130_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den130 ≠ 0 := by
  have he : eval ![v,N,Z] Den130=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^0 := by
    simp [Den130,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den131 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 10))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))))
theorem Den131_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den131 ≠ 0 := by
  have he : eval ![v,N,Z] Den131=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^0 := by
    simp [Den131,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den132 : Expr 3 := (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 10))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 8))) (.mul (.int (-2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (-1)) (.pow (.var 0) 2)))))
theorem Den132_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den132 ≠ 0 := by
  have he : eval ![v,N,Z] Den132=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^0 := by
    simp [Den132,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den133 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))
theorem Den133_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den133 ≠ 0 := by
  have he : eval ![v,N,Z] Den133=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^10*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den133,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 10 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den134 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))
theorem Den134_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den134 ≠ 0 := by
  have he : eval ![v,N,Z] Den134=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den134,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den135 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))
theorem Den135_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den135 ≠ 0 := by
  have he : eval ![v,N,Z] Den135=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den135,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den136 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))
theorem Den136_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den136 ≠ 0 := by
  have he : eval ![v,N,Z] Den136=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^10*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den136,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den137 : Expr 3 := (.add (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 12))) (.mul (.int (-2)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 10)))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))) (.mul (.int (-2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8))))) (.add (.add (.mul (.int (4)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.int (1))))))
theorem Den137_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den137 ≠ 0 := by
  have he : eval ![v,N,Z] Den137=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^0 := by
    simp [Den137,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den138 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1))))))
theorem Den138_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den138 ≠ 0 := by
  have he : eval ![v,N,Z] Den138=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den138,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den139 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1))))))
theorem Den139_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den139 ≠ 0 := by
  have he : eval ![v,N,Z] Den139=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den139,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den140 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))))
theorem Den140_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den140 ≠ 0 := by
  have he : eval ![v,N,Z] Den140=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den140,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den141 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))))
theorem Den141_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den141 ≠ 0 := by
  have he : eval ![v,N,Z] Den141=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den141,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den142 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 2) 1)))))
theorem Den142_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den142 ≠ 0 := by
  have he : eval ![v,N,Z] Den142=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den142,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den143 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 2) 1)))))
theorem Den143_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den143 ≠ 0 := by
  have he : eval ![v,N,Z] Den143=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den143,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den144 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 18) (.pow (.var 1) 10))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2)))))
theorem Den144_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den144 ≠ 0 := by
  have he : eval ![v,N,Z] Den144=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^0 := by
    simp [Den144,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den145 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 18) (.pow (.var 1) 10))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2)))))
theorem Den145_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den145 ≠ 0 := by
  have he : eval ![v,N,Z] Den145=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^0 := by
    simp [Den145,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den146 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))
theorem Den146_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den146 ≠ 0 := by
  have he : eval ![v,N,Z] Den146=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^12*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den146,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 12 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den147 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))
theorem Den147_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den147 ≠ 0 := by
  have he : eval ![v,N,Z] Den147=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den147,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den148 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))
theorem Den148_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den148 ≠ 0 := by
  have he : eval ![v,N,Z] Den148=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den148,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den149 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))
theorem Den149_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den149 ≠ 0 := by
  have he : eval ![v,N,Z] Den149=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^12*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den149,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 12 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den150 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 18) (.pow (.var 1) 12))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))))
theorem Den150_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den150 ≠ 0 := by
  have he : eval ![v,N,Z] Den150=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^0 := by
    simp [Den150,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den151 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 18) (.pow (.var 1) 12))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))))
theorem Den151_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den151 ≠ 0 := by
  have he : eval ![v,N,Z] Den151=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^0 := by
    simp [Den151,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den152 : Expr 3 := (.add (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 18) (.pow (.var 1) 12))) (.mul (.int (-2)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 10)))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 8))) (.mul (.int (-2)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))))) (.add (.add (.mul (.int (4)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.mul (.int (-2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4)))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (1)) (.pow (.var 0) 2))))))
theorem Den152_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den152 ≠ 0 := by
  have he : eval ![v,N,Z] Den152=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^0 := by
    simp [Den152,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 0 hZ))
def Den153 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))))
theorem Den153_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den153 ≠ 0 := by
  have he : eval ![v,N,Z] Den153=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den153,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den154 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))))
theorem Den154_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den154 ≠ 0 := by
  have he : eval ![v,N,Z] Den154=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den154,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den155 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.pow (.var 2) 1))))))
theorem Den155_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den155 ≠ 0 := by
  have he : eval ![v,N,Z] Den155=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den155,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den156 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.pow (.var 2) 1))))))
theorem Den156_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den156 ≠ 0 := by
  have he : eval ![v,N,Z] Den156=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den156,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den157 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))
theorem Den157_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den157 ≠ 0 := by
  have he : eval ![v,N,Z] Den157=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^8*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den157,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den158 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))
theorem Den158_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den158 ≠ 0 := by
  have he : eval ![v,N,Z] Den158=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^8*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den158,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den159 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))
theorem Den159_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den159 ≠ 0 := by
  have he : eval ![v,N,Z] Den159=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^14*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^8*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den159,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 14 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den160 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))))
theorem Den160_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den160 ≠ 0 := by
  have he : eval ![v,N,Z] Den160=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^8*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den160,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den161 : Expr 3 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1)))))
theorem Den161_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den161 ≠ 0 := by
  have he : eval ![v,N,Z] Den161=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^3*Z^1 := by
    simp [Den161,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den162 : Expr 3 := (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1)))))
theorem Den162_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den162 ≠ 0 := by
  have he : eval ![v,N,Z] Den162=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^3*Z^1 := by
    simp [Den162,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den163 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))))
theorem Den163_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den163 ≠ 0 := by
  have he : eval ![v,N,Z] Den163=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^8*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den163,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den164 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))
theorem Den164_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den164 ≠ 0 := by
  have he : eval ![v,N,Z] Den164=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^14*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^8*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*Z^1 := by
    simp [Den164,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 14 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den165 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))))
theorem Den165_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den165 ≠ 0 := by
  have he : eval ![v,N,Z] Den165=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den165,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den166 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))))
theorem Den166_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den166 ≠ 0 := by
  have he : eval ![v,N,Z] Den166=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^1*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den166,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den167 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1)))))))
theorem Den167_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den167 ≠ 0 := by
  have he : eval ![v,N,Z] Den167=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den167,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den168 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 16) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.pow (.var 2) 1))))))
theorem Den168_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den168 ≠ 0 := by
  have he : eval ![v,N,Z] Den168=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den168,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den169 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 16) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.pow (.var 2) 1))))))
theorem Den169_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den169 ≠ 0 := by
  have he : eval ![v,N,Z] Den169=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den169,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den170 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))))
theorem Den170_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den170 ≠ 0 := by
  have he : eval ![v,N,Z] Den170=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^10*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den170,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 10 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den171 : Expr 3 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 1)))))
theorem Den171_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den171 ≠ 0 := by
  have he : eval ![v,N,Z] Den171=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^3*Z^1 := by
    simp [Den171,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den172 : Expr 3 := (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 1)))))
theorem Den172_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den172 ≠ 0 := by
  have he : eval ![v,N,Z] Den172=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^3*Z^1 := by
    simp [Den172,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den173 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))))
theorem Den173_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den173 ≠ 0 := by
  have he : eval ![v,N,Z] Den173=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^10*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den173,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den174 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))))
theorem Den174_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den174 ≠ 0 := by
  have he : eval ![v,N,Z] Den174=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^10*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den174,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 10 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den175 : Expr 3 := (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))
theorem Den175_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den175 ≠ 0 := by
  have he : eval ![v,N,Z] Den175=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^3*Z^1 := by
    simp [Den175,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den176 : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))))
theorem Den176_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den176 ≠ 0 := by
  have he : eval ![v,N,Z] Den176=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^10*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*Z^1 := by
    simp [Den176,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den177 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 16) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1)))))))
theorem Den177_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den177 ≠ 0 := by
  have he : eval ![v,N,Z] Den177=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den177,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den178 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 16) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1)))))))
theorem Den178_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den178 ≠ 0 := by
  have he : eval ![v,N,Z] Den178=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den178,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den179 : Expr 3 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 2) 1)))))
theorem Den179_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den179 ≠ 0 := by
  have he : eval ![v,N,Z] Den179=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^3*Z^1 := by
    simp [Den179,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den180 : Expr 3 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))
theorem Den180_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den180 ≠ 0 := by
  have he : eval ![v,N,Z] Den180=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^3*Z^1 := by
    simp [Den180,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den181 : Expr 3 := (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))
theorem Den181_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den181 ≠ 0 := by
  have he : eval ![v,N,Z] Den181=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^3*Z^1 := by
    simp [Den181,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den182 : Expr 3 := (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.mul (.pow (.var 1) 16) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))))
theorem Den182_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den182 ≠ 0 := by
  have he : eval ![v,N,Z] Den182=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^3*Z^1 := by
    simp [Den182,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den183 : Expr 3 := (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.mul (.pow (.var 1) 18) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 16) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))))) (.add (.add (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (3)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.pow (.var 2) 1))))))
theorem Den183_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den183 ≠ 0 := by
  have he : eval ![v,N,Z] Den183=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den183,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den184 : Expr 3 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))
theorem Den184_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den184 ≠ 0 := by
  have he : eval ![v,N,Z] Den184=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^8*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^3*Z^1 := by
    simp [Den184,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den185 : Expr 3 := (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.mul (.pow (.var 1) 16) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))))
theorem Den185_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den185 ≠ 0 := by
  have he : eval ![v,N,Z] Den185=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^8*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^3*Z^1 := by
    simp [Den185,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den186 : Expr 3 := (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.mul (.pow (.var 1) 18) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.mul (.pow (.var 1) 16) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))))) (.add (.add (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (3)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1)))))))
theorem Den186_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den186 ≠ 0 := by
  have he : eval ![v,N,Z] Den186=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den186,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den187 : Expr 3 := (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.mul (.pow (.var 1) 20) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.mul (.pow (.var 1) 18) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 16) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (-6)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (6)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))))) (.add (.add (.add (.mul (.mul (.int (6)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-6)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.pow (.var 2) 1))))))
theorem Den187_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den187 ≠ 0 := by
  have he : eval ![v,N,Z] Den187=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den187,eval,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den188 : Expr 3 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.mul (.pow (.var 1) 16) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))))
theorem Den188_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den188 ≠ 0 := by
  have he : eval ![v,N,Z] Den188=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^10*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^4*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^3*Z^1 := by
    simp [Den188,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 10 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 4 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den189 : Expr 3 := (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 28)) (.mul (.pow (.var 1) 18) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))))
theorem Den189_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den189 ≠ 0 := by
  have he : eval ![v,N,Z] Den189=(1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^10*(eval ![v,N,Z] TargetClosureSourceDenominators811.P1)^6*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^3*Z^1 := by
    simp [Den189,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P1,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 6 (TargetClosureSourceDenominators811.P1_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 hZ))
def Den190 : Expr 3 := (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.mul (.pow (.var 1) 20) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 26)) (.mul (.pow (.var 1) 18) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 16) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (-6)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (6)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))))) (.add (.add (.add (.mul (.mul (.int (6)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-6)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1)))))))
theorem Den190_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :
    eval ![v,N,Z] Den190 ≠ 0 := by
  have he : eval ![v,N,Z] Den190=(-1 : K)*(eval ![v,N,Z] TargetClosureSourceDenominators811.P0)^2*(eval ![v,N,Z] TargetClosureSourceDenominators811.P4)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P5)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P8)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P9)^3*(eval ![v,N,Z] TargetClosureSourceDenominators811.P14)^1*Z^1 := by
    simp [Den190,eval,TargetClosureSourceDenominators811.P0,TargetClosureSourceDenominators811.P4,TargetClosureSourceDenominators811.P5,TargetClosureSourceDenominators811.P8,TargetClosureSourceDenominators811.P9,TargetClosureSourceDenominators811.P14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (TargetClosureSourceDenominators811.P0_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P4_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P5_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P8_ne v N Z h))) (pow_ne_zero 3 (TargetClosureSourceDenominators811.P9_ne v N Z h))) (pow_ne_zero 1 (TargetClosureSourceDenominators811.P14_ne v N Z h))) (pow_ne_zero 1 hZ))
end
end JonesRec.Holonomic.SecondSourceTwoPrimitiveCoefficientGuards811
